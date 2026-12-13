import Bag.Reduction
import Bag.Product

namespace Bag.Form
open Sample Finset Real
open scoped Classical
noncomputable section
variable {I : Type} {s : Sample} (x : I → s.Var)

def squared (i : I) := Var.independentPair (x i) (x i)

theorem squared_joint (S : Finset I) :
    S.sup (squared x) = Var.independentPair (S.sup x) (S.sup x) := by
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.sup_empty]
    exact (sup_bot_eq (⊥:(s.pairLaw s).Var)).symm
  | insert i S _ ih => rw [sup_insert,sup_insert,ih,Var.pair_joint]; rfl

theorem squared_flat (hx : Uniform x) : Uniform (squared x) := by
  intro S
  rw [squared_joint]
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [Var.pair_mass,Var.pair_mass,hx S i k,hx S j l]

theorem squared_score (L : List (Finset I)) :
    evalList (squared x) L = 2 * evalList x L := by
  induction L with
  | nil => simp [evalList]
  | cons S L ih =>
    change H (S.sup (squared x)) + evalList (squared x) L =
      2 * (H (S.sup x) + evalList x L)
    rw [squared_joint,Var.pair_entropy,ih]
    ring

/-- Two independent copies turn the integral bit violation into a
    strict multiplicative gap greater than two. -/
theorem amplify [Fintype I] (F : Form I) (hx : Binary x) (bad : ¬ F.Good x) :
    2 * F.right (supportDB (squared x)) < F.left (supportDB (squared x)) := by
  have flat := squared_flat x hx.uniform
  obtain ⟨n,pos,gap⟩ := F.bit_gap x hx bad
  have strict : log 2 < evalList (squared x) F.neg - evalList (squared x) F.pos := by
    rw [squared_score,squared_score,← mul_sub,gap,← mul_assoc]
    have one : (1:ℝ) ≤ n := by exact_mod_cast pos
    exact lt_mul_of_one_lt_left (log_pos (by norm_num)) (by linarith only [one])
  have pr : 0 < (F.right (supportDB (squared x)) : ℝ) := by
    rw [F.right_support _ flat]
    exact exp_pos _
  rw [← F.support_log_ratio _ flat] at strict
  have actual := exp_lt_exp.mpr strict
  rw [exp_log (by norm_num : (0:ℝ) < 2),exp_log _,lt_div_iff₀ pr] at actual
  · exact_mod_cast actual
  rw [F.support_ratio _ flat]
  exact exp_pos _

#print axioms amplify
end
end Bag.Form
