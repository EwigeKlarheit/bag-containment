import Bag.EffectiveMeshEntropy
import Bag.EffectiveGridEval
import Bag.EffectiveMeshInstance
import Bag.EffectiveFiberGap
import Bag.EffectiveFiberAuxUpper
import Bag.EffectiveFiberAmplify

namespace Bag.Effective.Mesh.Grid
open Raw Form Reg Reg.Control Real
open scoped Classical
noncomputable section
variable {I W : Type} [Fintype I] [Fintype W] (b : Plan I W) (π : W → Finset I)

theorem amplified_input (h : Views b π) {s : Sample} (x : I → s.Var)
    (unif : Uniform x) (bad : ¬b.form.Good x) :
    ¬ (lhs b (idx b)).Bag (rhs b (idx b)) := by
  obtain ⟨t,y,_,gt⟩ := b.form.amplify_support x unif bad (2 * Aux.loss b)
  let d := supportDB y
  have hd : d.IsSet := support_set y
  have proj (r : I → t.Ω) (hr : d.A r = 1) (S : Finset I) :
      d.B S (Form.restrict S r) = 1 := by
    change Form.hit (Form.row y) r = 1 at hr
    unfold Form.hit at hr
    split at hr
    · rename_i he
      obtain ⟨i,rfl⟩ := he
      exact hit_self _ i
    · contradiction
  have upper := Aux.upper b π d h hd proj
  have lower := Aux.lower b π d _ _ h hd _ (P_on b π d) (N_on b π d)
  have pos (l : List I) : 0 < peak b (A π d) l := pow_pos (A_pos ..) _
  have all (L : List (List I)) : 0 < (L.map (peak b (A π d))).prod := by
    induction L with
    | nil => simp
    | cons l L ih => exact Nat.mul_pos (pos l) ih
  let u := ((b.pos.map (peak b (A π d))).prod * (b.neg.map (peak b (A π d))).prod)^b.copies
  have up : 0 < u := pow_pos (Nat.mul_pos (all _) (all _)) _
  intro contain
  have ctr := contain (X π t.Ω) (database b π d)
  rw [eval_lhs,eval_rhs,q_eq,p_eq] at ctr
  apply not_lt_of_ge ((lower.trans ctr).trans (Nat.mul_le_mul_left 2 upper))
  change 2 * (u * (Aux.loss b * b.form.right d)) < u * b.form.left d
  rw [mul_left_comm 2,←mul_assoc 2]
  exact Nat.mul_lt_mul_of_pos_left gt up

omit [Fintype I] in
theorem extract {D : Type} [Fintype D] (d : Input ar D)
    (bad : (rhs b (idx b)).eval d < (lhs b (idx b)).eval d) :
    Nonempty D ∧ ∃ (s : Sample) (x : I → s.Var), (∀ i, H (x i) ≤ log (Fintype.card D : ℝ)) ∧
      log 2 < evalList x b.form.neg - evalList x b.form.pos := by
  rw [eval_lhs,eval_rhs] at bad
  obtain ⟨t,gt⟩ := mark_extract b _ d bad
  exact ⟨⟨t⟩,gap b _ gt⟩

variable (c : Block) (n : ℕ) (a : Plan (Col (dims c n)) W)
  (ρ : W → Finset (Col (dims c n)))

theorem law (view : Views a ρ) (eq : a.form = inequality c n) :
    (lhs a (idx a)).Bag (rhs a (idx a)) ↔ ¬ Stops (code c n) (beginAt c n) := by
  constructor
  · intro h e
    obtain ⟨s,y,hy,bad⟩ := binary_failure _ _ e
    have inj : (y ∘ restore c) ∘ slot c (n:=n) = y := by
      funext v
      exact congrArg y (restore_slot c v)
    refine amplified_input a ρ view (y ∘ restore c) (hy.relabel _).uniform ?_ h
    rw [eq]; exact fun hc => bad (inj ▸ (good c _).mp hc)
  · intro nh D inst d
    by_contra! bad
    obtain ⟨_,s,x,_,hi⟩ := extract a d bad
    rw [eq] at hi
    have v := (good c x).mpr ((iip _ _).mpr nh s _)
    exact not_lt_of_ge (sub_nonpos.mpr v) ((log_pos (by norm_num : (1:ℝ) < 2)).trans hi)

theorem time_floor (eq : a.form = inequality c n) (t : ℕ) (h : Long c n t)
    {D : Type} [Fintype D] (d : Input ar D)
    (bad : (rhs a (idx a)).eval d < (lhs a (idx a)).eval d) :
    floorSize t < Fintype.card D := by
  obtain ⟨ne,s,x,cap,hi⟩ := extract a d bad
  rw [eq] at hi
  obtain ⟨i,hi⟩ := lower_entropy _ _ _ t h (gap_transfer c n x hi)
  have pos : 0 < (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ne
  have low : 0 < (floorSize t : ℝ) := by unfold floorSize; positivity
  exact_mod_cast (log_lt_log_iff low pos).mp (hi.trans_le (cap (slot c i)))

#print axioms amplified_input
#print axioms law
#print axioms time_floor
end
end Bag.Effective.Mesh.Grid
