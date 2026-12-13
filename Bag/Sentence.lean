import Bag.Chip

namespace Bag
open Charge
variable {α σ : Type*} [SemilatticeSup α] [OrderBot α] [Info α]
variable {e : ℝ} {p : ℕ}

/-- One local variable array per state. At most two exits per instruction
    (false = unconditional/zero, true = positive), two lanes per exit. -/
structure Values (σ α : Type*) extends Labels α where
  X : σ → Ix → α
  Y : σ → Bool → Ix → α
  R : σ → Bool → Bool → Ix → α

namespace Values
variable (v : Values σ α)

def lane (s : σ) (j z : Bool) (a : Action) (d : σ) :=
  v.localCost (v.R s j z) ⊞ moveCost (v.G a z) (v.Y s j) (v.R s j z) ⊞
    (Charge.all fun i => cond (v.R s j z i) (v.X d i))

def outcome (s : σ) (j : Bool) (a : Action) (d : σ) :=
  v.localCost (v.Y s j) ⊞ v.lane s j false a d ⊞ v.lane s j true a d ⊞
    (Charge.all fun i => mi (v.R s j false i) (v.R s j true i))

def direct (s : σ) (a : Action) (d : σ) :=
  v.outcome s false a d ⊞ (Charge.all fun i => cond (v.X s i) (v.Y s false i))

def branch (s : σ) (a : Action) (d k : σ) (D : Fin p → Ix → α) :=
  v.outcome s false .stay d ⊞ v.outcome s true a k ⊞
    (Charge.all fun i => cond (v.X s i) (v.Y s false i ⊔ v.Y s true i)) ⊞
    (Charge.all fun j => Charge.all fun i =>
      if j.val = 0 then cm (v.Y s false i) (D j i) (v.Y s true i)
      else cm (v.Y s true i) (D j i) (v.Y s false i))

def instruction (s : σ) : Ins σ → Charge
  | .halt => Charge.none
  | .stay d => v.direct s .stay d
  | .add₂ d => v.direct s .inc₂ d
  | .add₃ d => v.direct s .inc₃ d
  | .test₂ d k => v.branch s .dec₂ d k v.D₂
  | .test₃ d k => v.branch s .dec₃ d k v.D₃

def control [Fintype σ] (prog : σ → Ins σ) :=
  Charge.all fun s => v.localCost (v.X s) ⊞ v.instruction s (prog s)

/-- P in (75). -/
def penalty [Fintype σ] (prog : σ → Ins σ) := v.chip ⊞ v.control prog
def signal (s : σ) := J (v.X s 0) (v.Z 1) (v.T 0 1)

variable (o : Labels.Ready v.toLabels e) {s d k : σ} {a : Action} {j z : Bool}

def port (h : (v.lane s j z a d).Spec (4*e)) :
    Lane (o.gen a z) (v.Y s j) (v.X d) :=
  ⟨v.R s j z,h.1,(move_iff ..).mp h.2.1,h.2.2⟩

def exit (h : (v.outcome s j a d).Spec (4*e)) :
    Exit o.data v.Z a (v.X d) :=
  ⟨v.Y s j,h.1,o.gen a false,o.gen a true,v.port o h.2.1,v.port o h.2.2.1,h.2.2.2⟩

theorem direct_ok (h : (v.direct s a d).Spec (4*e)) :
    Direct o.data v.Z (v.X s) a (v.X d) :=
  ⟨v.exit o h.1,h.2⟩

theorem test_ok (D : Residue o.data v.Z p) (h : (v.branch s a d k D.D).Spec (4*e)) :
    Test D (v.X s) a (v.X d) (v.X k) := by
  refine ⟨v.exit o h.1,v.exit o h.2.1,h.2.2.1,?_⟩
  intro j i
  have main := h.2.2.2 j i
  change (if j.val = 0 then cm (v.Y s false i) (D.D j i) (v.Y s true i)
    else cm (v.Y s true i) (D.D j i) (v.Y s false i)).Spec (4*e) at main
  split at main <;> [rw [if_pos (by assumption)];rw [if_neg (by assumption)]] <;> exact main

theorem process {op : Ins σ} (h : (v.instruction s op).Spec (4*e)) :
    Valid v.X o.d₂ o.d₃ (v.X s) op := by
  cases op with
  | halt => exact trivial
  | stay d => exact v.direct_ok o (a:=.stay) h
  | add₂ d => exact v.direct_ok o (a:=.inc₂) h
  | add₃ d => exact v.direct_ok o (a:=.inc₃) h
  | test₂ d k => exact v.test_ok o (a:=.dec₂) o.d₂ h
  | test₃ d k => exact v.test_ok o (a:=.dec₃) o.d₃ h

variable [Fintype σ] (prog : σ → Ins σ)

def prepare : Labels.Ready v.toLabels (v.penalty prog).val :=
  Labels.ready (le_add_of_nonneg_right (v.control prog).nonneg)

theorem valid (s : σ) :
    Valid v.X (v.prepare prog).d₂ (v.prepare prog).d₃ (v.X s) (prog s) := by
  have h := (v.penalty prog).sound
    (show (v.penalty prog).val ≤ 4*(v.penalty prog).val by linarith only [(v.penalty prog).nonneg])
  exact v.process (v.prepare prog) (h.2 s).2

end Values

variable [Fintype σ] [Extract α] {prog : σ → Ins σ} (r : Run prog) (v : Values (St σ) α)
/-- From the actual, unconditional, finite inequality. No local error
    assumptions, box equations, or trace certificates are needed. -/
theorem universal (h : ∀ k, r.fires k) :
    v.signal (r.pc 0,0) ≤ 10^30 * (v.penalty (slow prog)).val :=
  r.nonhalt v.X (v.prepare _).z (v.valid _) h

theorem huge (n : ℕ) (h : ∀ k < n, r.fires k)
    (gap : 1+10^30 * (v.penalty (slow prog)).val < v.signal (r.pc 0,0)) :
    ∃ i, (2:ℝ)^(128*n) < H (v.X (r.pc n,0) i) :=
  r.obstruction v.X (v.prepare _).z (v.valid _) n h gap

#print axioms universal
#print axioms huge
end Bag
