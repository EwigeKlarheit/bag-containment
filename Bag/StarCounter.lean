import Bag.StarReverse

/- The set-input countermodel. All identities retain repetitions in both
   lists, and apply to the empty list and empty supports as well. -/
namespace Bag.Form
open Sample Finset Real
open scoped Classical
noncomputable section

variable {I : Type} (F : Form I) {s : Sample} (x : I → s.Var)
variable (flat : Uniform x)
include flat

theorem size_product (L : List (Finset I)) :
    ((L.map (supportDB x).size).prod : ℝ) = exp (evalList x L) := by
  induction L with
  | nil => simp [evalList]
  | cons S L ih =>
    rw [List.map_cons,List.prod_cons,Nat.cast_mul,size_support x flat,ih,← exp_add]
    rfl

variable [Fintype I]

theorem degree_product (L : List (Finset I)) (i : s.Ω) :
    ((L.map (fun S => (supportDB x).degree S (row x i))).prod : ℝ) =
      exp (L.length * H (univ.sup x) - evalList x L) := by
  induction L with
  | nil => simp [evalList]
  | cons S L ih =>
    rw [List.map_cons,List.prod_cons,Nat.cast_mul,degree_support x flat,ih,← exp_add]
    simp only [evalList,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    congr 1
    ring

theorem row_count : (∑ y, (hit (row x) y : ℝ)) = exp (H (univ.sup x)) := by
  simpa only [mul_one,mean_const] using row_sum x flat (fun _ => 1)

theorem left_support :
    (F.left (supportDB x) : ℝ) =
      exp ((F.copies : ℝ) * H (univ.sup x)) := by
  simp only [left,Nat.cast_pow,Nat.cast_sum,weight_support,row_count x flat,exp_nat_mul]

theorem right_support :
    (F.right (supportDB x) : ℝ) =
      exp ((F.copies : ℝ) * H (univ.sup x) - evalList x F.neg + evalList x F.pos) := by
  have rows :
      (∑ y, (((F.weight (supportDB x) y) ^ F.copies *
        (F.neg.map fun S => (supportDB x).degree S y).prod : ℕ) : ℝ)) =
      (∑ y, (hit (row x) y : ℝ)) * exp (F.neg.length * H (univ.sup x) - evalList x F.neg) := by
    rw [sum_mul]
    refine sum_congr rfl (fun y _ => ?_)
    rw [weight_support,Nat.cast_mul,Nat.cast_pow]
    by_cases h : ∃ i, row x i = y
    · obtain ⟨i,rfl⟩ := h
      rw [hit_self,Nat.cast_one,one_pow,degree_product x flat]
    · simp [hit,h,copies]
  rw [right,Nat.cast_mul,Nat.cast_sum,rows,row_count x flat,size_product x flat,← exp_add,← exp_add]
  simp only [copies,Nat.cast_add,Nat.cast_one]
  congr 1
  ring

/-- Exact multiplicative gap on the projected support database. -/
theorem support_ratio :
    (F.left (supportDB x) : ℝ) / F.right (supportDB x) =
      exp (evalList x F.neg - evalList x F.pos) := by
  rw [F.left_support x flat,F.right_support x flat,← exp_sub]
  congr 1
  ring

theorem support_log_ratio :
    log ((F.left (supportDB x) : ℝ) / F.right (supportDB x)) =
      evalList x F.neg - evalList x F.pos := by
  rw [F.support_ratio x flat,log_exp]

theorem support_iff : F.left (supportDB x) ≤ F.right (supportDB x) ↔ F.Good x := by
  rw [← Nat.cast_le (α := ℝ),F.left_support x flat,F.right_support x flat,exp_le_exp,Good]
  constructor <;> intro e <;> linarith only [e]

/-- Every violation on a family with flat projections already has a set
    database witness over the original finite outcome type. -/
theorem counter (h : ¬ F.Good x) : ¬ F.SetInput :=
  fun hold => h ((F.support_iff x flat).mp (hold _ (supportDB x) (support_set x)))

#print axioms support_ratio
#print axioms support_log_ratio
#print axioms support_iff
#print axioms counter
end
end Bag.Form
