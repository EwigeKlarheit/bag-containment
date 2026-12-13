import Bag.EffectiveUndecidable
import Bag.Size

/- A stationary interpreter for the prefix followed by a finite counter
   program.  We keep the time estimate in actual (pre-delay) steps. -/
namespace Bag.Effective
open Reg Reg.Control
noncomputable section

private theorem splitFinite {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    [Finite α] (f : α → β → γ) (hf : ∀ i, Primrec (f i)) (d : γ) : Primrec₂ f := by
  classical
  have aux (l : List α) : ∃ g : α × β → γ, Primrec g ∧ ∀ x, x.1 ∈ l → g x = f x.1 x.2 := by
    induction l with
    | nil => exact ⟨_, Primrec.const d, fun x h => False.elim (by simp at h)⟩
    | cons a l ih =>
      obtain ⟨g,hg,e⟩ := ih
      refine ⟨_, Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const a))
        ((hf a).comp Primrec.snd) hg, fun x h => ?_⟩
      by_cases k : x.1 = a
      · simp [k]
      · simpa [k] using e x (by simpa [k] using h)
  obtain ⟨l,_,hl⟩ := Finite.exists_univ_list α
  obtain ⟨g,hg,e⟩ := aux l
  exact .mk (hg.of_eq fun x => e x (hl x.1))

variable (b : Block)

abbrev U := ℕ ⊕ Option b.L
def inc (n : ℕ) : Control b n → U b := Sum.map Fin.val id

def instr : U b → Ins (U b)
  | .inl 0 => .stay (.inr (some b.start))
  | .inl (k+1) => .add₂ (.inl k)
  | .inr none => .halt
  | .inr (some a) => (b.code a).map (Sum.elim (fun i => .inr (some i)) (fun _ => .inr none))

theorem instr_inc (n : ℕ) (i : Control b n) :
    instr b (inc b n i) = (code b n i).map (inc b n) := by
  rcases i with ⟨_|k,h⟩|(_|a)
  · rfl
  · rfl
  · rfl
  · have e (x : b.L ⊕ Bool) :
        (Sum.elim (fun i => Sum.inr (some i)) (fun _ => Sum.inr none) x : U b) =
        inc b n (Sum.elim (entry b n) (fun _ => terminal b n) x) := by cases x <;> rfl
    simp only [inc,Sum.map_inr,id_eq,instr,code]
    cases b.code a <;> simp only [Ins.map,e,inc]

def step (x : Cfg (U b)) := execute x.1 (instr b x.1) x.2.1 x.2.2

theorem sim (n k : ℕ) :
    (step b)^[k] (.inl n,0,0) = Prod.map (inc b n) id (path (code b n) (beginAt b n) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,path]
    generalize path (code b n) (beginAt b n) k = x
    rcases x with ⟨s,u,v⟩
    simp only [step,Prod.map,id_eq,instr_inc]
    cases code b n s <;> cases u <;> cases v <;> rfl

def test {σ : Type} : Ins σ → Bool
  | .halt => true
  | _ => false

def stopped (n k : ℕ) := test (instr b ((step b)^[k] (.inl n,0,0)).1)

theorem stopped_iff (n k : ℕ) :
    stopped b n k = true ↔ code b n ((machine (code b n) (beginAt b n)).pc k) = .halt := by
  simp only [stopped,sim,Prod.map,instr_inc,machine]
  cases code b n (path (code b n) (beginAt b n) k).1 <;> simp [Ins.map,test]

section
variable [Primcodable b.L]

theorem pr_op (s : U b) (i : Ins (U b)) :
    Primrec (fun x : Cfg (U b) => execute s i x.2.1 x.2.2) := by
  have u : Primrec (fun x : Cfg (U b) => x.2.1) := Primrec.fst.comp Primrec.snd
  have v : Primrec (fun x : Cfg (U b) => x.2.2) := Primrec.snd.comp Primrec.snd
  cases i with
  | halt => exact (Primrec.const s).pair (u.pair v)
  | stay d => exact (Primrec.const d).pair (u.pair v)
  | add₂ d => exact (Primrec.const d).pair ((Primrec.succ.comp u).pair v)
  | add₃ d => exact (Primrec.const d).pair (u.pair (Primrec.succ.comp v))
  | test₂ d j =>
    refine (Primrec.nat_casesOn u ((Primrec.const d).pair ((Primrec.const 0).pair v))
      ((Primrec.const j).pair (Primrec.snd.pair (v.comp Primrec.fst))).to₂).of_eq ?_
    rintro ⟨_,_|u,v⟩ <;> rfl
  | test₃ d j =>
    refine (Primrec.nat_casesOn v ((Primrec.const d).pair (u.pair (Primrec.const 0)))
      ((Primrec.const j).pair ((u.comp Primrec.fst).pair Primrec.snd)).to₂).of_eq ?_
    rintro ⟨_,u,_|v⟩ <;> rfl

theorem pr_step : Primrec (step b) := by
  let g (x : Cfg (U b)) (k : ℕ) := execute (.inl k) (instr b (.inl k)) x.2.1 x.2.2
  let h (x : Cfg (U b)) (l : Option b.L) := execute (.inr l) (instr b (.inr l)) x.2.1 x.2.2
  have hg : Primrec₂ g := by
    have u : Primrec (fun x : Cfg (U b) × ℕ => x.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have v : Primrec (fun x : Cfg (U b) × ℕ => x.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    refine .mk ((Primrec.nat_casesOn (Primrec.snd (α:=Cfg (U b)) (β:=ℕ))
      ((Primrec.const (.inr (some b.start) : U b)).pair (u.pair v))
      ((Primrec.sumInl.comp Primrec.snd).pair
        (((Primrec.succ.comp u).comp Primrec.fst).pair (v.comp Primrec.fst))).to₂).of_eq ?_)
    rintro ⟨_,_|k⟩ <;> rfl
  have hh : Primrec₂ h :=
    (splitFinite (fun l x => h x l) (fun l => pr_op b (.inr l) _) (.inl 0,0,0)).swap
  refine (Primrec.sumCasesOn Primrec.fst hg hh).of_eq ?_
  rintro ⟨_|_,u,v⟩ <;> rfl

theorem pr_stopped : Primrec₂ (stopped b) := by
  have t : Primrec (fun x : U b => test (instr b x)) := by
    have hr : Primrec (fun x : Option b.L => test (instr b (.inr x))) := Primrec.dom_finite _
    refine (Primrec.sumCasesOn (Primrec.id (α:=U b)) (Primrec.const false).to₂
      (hr.comp Primrec.snd).to₂).of_eq ?_
    rintro ((_|k)|_) <;> rfl
  exact .mk (t.comp (Primrec.fst.comp (Primrec.nat_iterate Primrec.snd
    ((Primrec.sumInl.comp Primrec.fst).pair (Primrec.const (0,0))) ((pr_step b).comp Primrec.snd).to₂)))
end

theorem persists (n i j : ℕ) (h : stopped b n i = true) (le : i ≤ j) :
    stopped b n j = true := by
  rw [stopped_iff] at *
  induction j,le using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    simp only [machine] at ih ⊢
    rw [path]
    simp only [ih,execute]

def Long (b : Block) (n t : ℕ) := ∀ k < t, (machine (code b n) (beginAt b n)).fires k

/-- No computable function of the input is large enough for every
    terminating run, even on this fixed universal control. -/
theorem unbounded_clock :
    ∃ b : Block, ∀ f : ℕ → ℕ, Computable f →
      ∃ n t, Stops (code b (2^n)) (beginAt b (2^n)) ∧ Long b (2^n) t ∧ f n < t := by
  obtain ⟨a,ha⟩ := universal_not_re
  obtain ⟨b,hb⟩ := compile_loop a
  letI : Primcodable b.L := Primcodable.ofEquiv _ (Fintype.equivFin b.L)
  refine ⟨b,fun f hf => ?_⟩
  by_contra hn
  have eq (n : ℕ) : Terminates a n ↔ stopped b (2^n) (f n) = true := by
    rw [← exact_simulation a b hb n]
    constructor
    · intro hs
      obtain ⟨t,ht,e⟩ := finished _ _ hs
      exact persists b _ t _ ((stopped_iff _ _ _).mpr e)
        (le_of_not_gt (fun gt => hn ⟨n,t,hs,ht,gt⟩))
    · exact fun e => ⟨_,(stopped_iff _ _ _).mp e⟩
  apply ha
  apply ComputablePred.to_re
  apply ComputablePred.not
  exact ComputablePred.computable_iff.mpr ⟨_,(pr_stopped b).to_comp.comp pr_two.to_comp hf,
    funext fun n => propext (eq n)⟩

theorem below_floor (t : ℕ) : t ≤ floorSize t := by
  have : t ≤ 128*t := by omega
  exact this.trans ((Nat.lt_two_pow_self).le.trans Nat.lt_two_pow_self.le)

#print axioms unbounded_clock
end
end Bag.Effective
