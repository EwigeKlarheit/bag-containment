import Bag.Amplify

/- Repeated independent powers of a flat witness absorb any fixed
   multiplicative loss. No integral bit-gap hypothesis is needed. -/
namespace Bag.Form
open Real
noncomputable section

variable {I : Type} (F : Form I) {s : Sample} (x : I → s.Var)

theorem amplify_score (hu : Uniform x) (bad : ¬ F.Good x) (n : ℕ) :
    ∃ (t : Sample) (y : I → t.Var), Uniform y ∧
      ((n : ℝ) + 1) * (evalList x F.neg - evalList x F.pos) ≤
        evalList y F.neg - evalList y F.pos := by
  have pos : 0 < evalList x F.neg - evalList x F.pos :=
    sub_pos.mpr (lt_of_not_ge bad)
  induction n with
  | zero => exact ⟨s,x,hu,by simp⟩
  | succ n ih =>
    obtain ⟨t,y,hy,b⟩ := ih
    refine ⟨t.pairLaw t, squared y, squared_flat y hy, ?_⟩
    rw [squared_score,squared_score,Nat.cast_succ]
    linarith only [b, mul_nonneg (Nat.cast_nonneg n) pos.le]

variable [Fintype I]

theorem amplify_support (hu : Uniform x) (bad : ¬ F.Good x) (C : ℕ) :
    ∃ (t : Sample) (y : I → t.Var), Uniform y ∧
      C * F.right (supportDB y) < F.left (supportDB y) := by
  have pos : 0 < evalList x F.neg - evalList x F.pos :=
    sub_pos.mpr (lt_of_not_ge bad)
  obtain ⟨n,hn⟩ := exists_nat_gt ((C : ℝ) / (evalList x F.neg - evalList x F.pos))
  obtain ⟨t,y,hy,b⟩ := F.amplify_score x hu bad n
  have pr : 0 < (F.right (supportDB y) : ℝ) := by
    rw [F.right_support y hy]
    exact exp_pos _
  have strict : (C : ℝ) < (F.left (supportDB y) : ℝ) / F.right (supportDB y) := by
    rw [F.support_ratio y hy]
    linarith only [(div_lt_iff₀ pos).mp hn, pos, b,
      add_one_le_exp (evalList y F.neg - evalList y F.pos)]
  refine ⟨t,y,hy,?_⟩
  exact_mod_cast (lt_div_iff₀ pr).mp strict

theorem amplify_uniform (hu : Uniform x) (bad : ¬ F.Good x) (C : ℕ) :
    ∃ (D : Type) (_ : Fintype D) (d : DB I D), d.IsSet ∧ C * F.right d < F.left d := by
  obtain ⟨t,y,_,gap⟩ := F.amplify_support x hu bad C
  exact ⟨t.Ω,t.fin,supportDB y,support_set y,gap⟩

#print axioms amplify_score
#print axioms amplify_support
#print axioms amplify_uniform
end
end Bag.Form
