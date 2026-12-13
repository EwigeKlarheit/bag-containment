import Bag.Clock
namespace Bag.Rank
open Finset
variable {Ω σ : Type*} [DecidableEq Ω]

structure Tape (σ Ω : Type*) where
  X : σ → Finset Ω
  Y : σ → Bool → Finset Ω
  R : σ → Bool → Bool → Finset Ω

namespace Tape

variable (v : Tape σ Ω) (c : Clock Ω)

structure Send (s : σ) (j : Bool) (a : Action) (d : σ) : Prop where
  send : ∀ z, ∀ x ∈ v.Y s j, c.G a z x ∈ v.R s j z
  inside : ∀ z, v.R s j z ⊆ v.X d
  sep : ∀ x ∈ v.R s j false, x ∉ v.R s j true

def Go (s : σ) (a : Action) (d : σ) : Prop :=
  v.Send c s false a d ∧ v.X s ⊆ v.Y s false

structure Guard (s : σ) (a : Action) (d k : σ) (p : ℕ) : Prop where
  hold : v.Send c s false .stay d
  change : v.Send c s true a k
  split : v.X s ⊆ v.Y s false ∪ v.Y s true
  zero : ∀ j : Fin p, j.val = 0 → ∀ x ∈ v.Y s false, x ∉ c.D p j
  pos : ∀ j : Fin p, j.val ≠ 0 → ∀ x ∈ v.Y s true, x ∉ c.D p j

def Fits (s : σ) : Ins σ → Prop
  | .halt => True
  | .stay d => v.Go c s .stay d
  | .add₂ d => v.Go c s .inc₂ d
  | .add₃ d => v.Go c s .inc₃ d
  | .test₂ d k => v.Guard c s .dec₂ d k 2
  | .test₃ d k => v.Guard c s .dec₃ d k 3

noncomputable section
variable (K : Type*) [DivisionRing K] [Fintype Ω]

def values : Values σ (Space K Ω) where
  toLabels := c.letters K
  X s := proj K (v.X s)
  Y s j := proj K (v.Y s j)
  R s j z := proj K (v.R s j z)

/-- Coordinate projections of a common independent word. No disjointness
    assumption is needed between W and either of the other projections. -/
theorem conditional_sep {U V : Finset Ω} (W : Finset Ω) (h : ∀ x ∈ U, x ∉ V) (i : Ix) :
    J (proj K U i) (proj K V i) (proj K W i) = 0 := by
  have e : (U∪W) ∩ (V∪W) = W := by
    ext x
    simp only [mem_inter,mem_union]
    constructor
    · rintro ⟨a,b⟩
      rcases a with a|a
      · exact b.resolve_left (h x a)
      exact a
    · exact fun hw => ⟨.inr hw,.inr hw⟩
  have u : (U∪W) ∪ (V∪W) = (U∪V) ∪ W := by
    ext x; simp; tauto
  have t := card_union_add_card_inter (U∪W) (V∪W)
  rw [e,u] at t
  have t' : (((U∪V)∪W).card:ℝ)+W.card = ((U∪W).card:ℝ)+(V∪W).card := by exact_mod_cast t
  simp only [J,← proj_pair,size]
  linarith only [t']

variable {s d k : σ} {a : Action} {j : Bool} {p : ℕ}

theorem lane (h : v.Send c s j a d) (z : Bool) :
    ((v.values c K).lane s j z a d).Spec 0 :=
  ⟨c.local_zero K _,(move_iff ..).mpr (deliver K (h.send z)),
    fun i => c_le (proj_mono K (h.inside z) i)⟩

theorem outcome (h : v.Send c s j a d) :
    ((v.values c K).outcome s j a d).Spec 0 :=
  ⟨c.local_zero K _,v.lane c K h false,v.lane c K h true,fun i => (sep K h.sep i).le⟩

theorem direct (h : v.Go c s a d) :
    ((v.values c K).direct s a d).Spec 0 :=
  ⟨v.outcome c K h.1,fun i => c_le (proj_mono K h.2 i)⟩

theorem branch (h : v.Guard c s a d k p) :
    ((v.values c K).branch s a d k (fun j => proj K (c.D p j))).Spec 0 := by
  refine ⟨v.outcome c K h.hold,v.outcome c K h.change,?_,?_⟩
  · intro i
    have l := proj_mono K h.split i
    rw [proj_pair] at l
    exact c_le l
  · intro j i
    change (if j.val = 0 then Charge.cm (proj K (v.Y s false) i) (proj K (c.D p j) i) (proj K (v.Y s true) i)
      else Charge.cm (proj K (v.Y s true) i) (proj K (c.D p j) i) (proj K (v.Y s false) i)).Spec 0
    split
    · exact (conditional_sep K _ (h.zero j (by assumption)) i).le
    · exact (conditional_sep K _ (h.pos j (by assumption)) i).le

theorem instruction {op : Ins σ} (h : v.Fits c s op) :
    ((v.values c K).instruction s op).Spec 0 := by
  cases op with
  | halt => exact trivial
  | stay d => exact v.direct c K (a:=.stay) h
  | add₂ d => exact v.direct c K (a:=.inc₂) h
  | add₃ d => exact v.direct c K (a:=.inc₃) h
  | test₂ d k => exact v.branch c K (p:=2) (a:=.dec₂) h
  | test₃ d k => exact v.branch c K (p:=3) (a:=.dec₃) h

variable [Fintype σ] {prog : σ → Ins σ} {B : ℝ}

theorem total (ok : c.Ok B) (h : ∀ s, v.Fits c s (prog s)) :
    ((v.values c K).penalty prog).val ≤ 960*B := by
  have eq : ((v.values c K).control prog).val = 0 :=
    Charge.exact0 _ (fun s => ⟨c.local_zero K _,v.instruction c K (h s)⟩)
  change (c.letters K).chip.val + ((v.values c K).control prog).val ≤ _
  rw [eq,add_zero]
  exact c.cover K ok

omit [Fintype σ] in
theorem large {W : Finset Ω} (w : W ⊆ c.Z) (send : ∀ p ∈ W, c.shift 1 p ∈ v.X s) :
    (W.card:ℝ) ≤ (v.values c K).signal s :=
  overlap K (i:=0) (j:=1) (by decide) w send

end
end Tape
end Bag.Rank
