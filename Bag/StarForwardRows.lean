import Bag.StarForwardGibbs

namespace Bag.Form.Forward
open Finset Real Sample
open scoped Classical
noncomputable section

section Support
variable {α : Type} [Fintype α] (w : α → ℕ)

def support := univ.filter fun a => 0 < w a

theorem support_sum : ∑ i : ↥(support w), w i.val = ∑ i, w i := by
  rw [sum_coe_sort]
  apply sum_subset (subset_univ _)
  intro i _ hi
  simpa only [support,mem_filter,mem_univ,true_and,not_lt,Nat.le_zero] using hi

variable (h : 0 < ∑ a, w a)

def sample : Sample where
  Ω := ↥(support w)
  p i := (w i.val : ℝ) / ((∑ a, w a) : ℕ)
  pos i := by
    have pos : 0 < w i.val := (mem_filter.mp i.property).2
    exact div_pos (by exact_mod_cast pos) (by exact_mod_cast h)
  norm := by
    rw [← sum_by,← Nat.cast_sum,support_sum]
    exact div_self (by exact_mod_cast h.ne')

def row (i : (sample w h).Ω) : α := i.val

theorem injective : Function.Injective (row w h) := fun _ _ e => Subtype.ext e

theorem row_pos (i : (sample w h).Ω) : 0 < w (row w h i) := (mem_filter.mp i.property).2

theorem restrict_sum (g : α → ℕ) :
    ∑ i : (sample w h).Ω, g (row w h i) ≤ ∑ a, g a := by
  change (∑ i : ↥(support w), g i.val) ≤ _
  rw [sum_coe_sort]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- The left Gibbs distribution exactly attains the variational formula. -/
theorem variational :
    log ((∑ a, w a) : ℕ) = (sample w h).rowEntropy +
      (sample w h).mean (fun i => log (w (row w h i) : ℝ)) := by
  let s := sample w h
  rw [rowEntropy,← mean_add]
  refine (s.mean_const _).symm.trans (s.mean_congr ?_)
  intro i
  change _ = -log ((w (row w h i) : ℝ) / ((∑ a, w a) : ℕ)) + _
  rw [log_div (by exact_mod_cast (row_pos w h i).ne') (by exact_mod_cast h.ne')]
  ring

end Support

variable {I D : Type} {s : Sample} (y : s.Ω → I → D)

def coords (i : I) : s.Var := s.obs (fun j => y j i)

theorem projection (S : Finset I) :
    S.sup (coords y) = s.obs (fun i => restrict S (y i)) := by
  have eq (i j : s.Ω) : (S.sup (coords y)).same i j ↔ ∀ k ∈ S, y i k = y j k := by
    induction S using Finset.induction with
    | empty => simp
    | insert k S _ ih =>
      rw [sup_insert,Var.joint,ih,Finset.forall_mem_insert]; rfl
  apply le_antisymm <;> apply Var.le <;> intro i j e
  · rw [eq]; intro k hk; exact congrFun (observed.mp e) ⟨k,hk⟩
  · apply observed.mpr; funext k; exact (eq i j).mp e k.val k.property

variable [Fintype I] [Fintype D] (d : DB I D)

/-- A projection fiber of the positive rows injects into the compatible
    full rows, each of which contributes at least one to the degree. -/
theorem degree_cap (S : Finset I) (inj : Function.Injective y)
    (pos : ∀ i, 0 < d.A (y i)) (i : s.Ω) :
    ((S.sup (coords y)).fiber i).card ≤ d.degree S (y i) := by
  let T := (S.sup (coords y)).fiber i
  let g := fun z => if restrict S z = restrict S (y i) then d.A z else 0
  calc
    T.card = ∑ _j ∈ T, 1 := by simp
    _ ≤ ∑ j ∈ T, g (y j) := by
      apply sum_le_sum
      intro j hj
      have rel := Var.member.mp hj
      rw [projection] at rel
      exact (show (1:ℕ) ≤ d.A (y j) from pos j).trans_eq (if_pos (observed.mp rel)).symm
    _ = ∑ z ∈ T.image y, g z := (sum_image (fun _ _ _ _ e => inj e)).symm
    _ ≤ ∑ z, g z := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem log_degree (S : Finset I) (inj : Function.Injective y)
    (pos : ∀ i, 0 < d.A (y i)) :
    (∀ i, 0 < d.degree S (y i)) ∧ s.rowEntropy ≤
      H (S.sup (coords y)) + s.mean (fun i => log (d.degree S (y i) : ℝ)) := by
  refine s.log_fibers _ _ (degree_cap y d S inj pos) ?_
  intro i j e
  rw [projection,observed] at e
  unfold DB.degree
  rw [e]

omit [Fintype I] in
theorem log_size (S : Finset I) (pos : ∀ i, 0 < d.B S (restrict S (y i))) :
    0 < d.size S ∧ H (S.sup (coords y)) ≤ log (d.size S : ℝ) := by
  rw [projection]
  exact s.log_total (fun i => restrict S (y i)) (d.B S) pos

#print axioms variational
#print axioms log_degree
#print axioms log_size
end
end Bag.Form.Forward
