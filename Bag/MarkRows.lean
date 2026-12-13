import Bag.MarkStar

/- The diagonal mark estimate is purely combinatorial, including when
   the relation or even the ambient domain is empty. -/
namespace Bag.Form
open Finset
open scoped Classical
noncomputable section

variable {I D : Type} [Fintype I] [Fintype D]
variable (F : Form I) (d : DB I D)

private theorem list_mono {α : Type} (f g : α → ℕ) (L : List α) (h : ∀ x, f x ≤ g x) :
    (L.map f).prod ≤ (L.map g).prod := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih => exact Nat.mul_le_mul (h a) ih

private theorem list_pos {α : Type} (f : α → ℕ) (L : List α) (h : ∀ x, 0 < f x) :
    0 < (L.map f).prod := by
  induction L with
  | nil => exact Nat.zero_lt_one
  | cons a L ih => exact Nat.mul_pos (h a) ih

omit [Fintype I] [Fintype D] in
theorem a_positive (x : I → D) (h : 0 < F.weight d x) : 0 < d.A x := by
  by_contra! bad
  simp [weight,Nat.eq_zero_of_le_zero bad] at h

/-- One row, with all copies identified, is bounded by the entire right query. -/
theorem single_row (x : I → D) : F.weight d x ^ F.copies ≤ F.right d := by
  by_cases positive : 0 < F.weight d x
  · have a := F.a_positive d x positive
    have terms : 0 < (F.pos.map fun S => d.B S (restrict S x)).prod := by
      by_contra! bad
      rw [weight,Nat.eq_zero_of_le_zero bad,mul_zero] at positive
      exact lt_irrefl _ positive
    have sizes := terms.trans_le (list_mono _ d.size F.pos (fun S =>
      single_le_sum (f:=d.B S) (fun _ _ => Nat.zero_le _) (mem_univ (restrict S x))))
    have deg (S : Finset I) : 0 < d.degree S x := by
      let g := fun z => if restrict S z = restrict S x then d.A z else 0
      have row : 0 < g x := by simpa [g] using a
      exact row.trans_le (single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) (mem_univ x))
    let G (z : I → D) := F.weight d z ^ F.copies * (F.neg.map fun S => d.degree S z).prod
    calc
      _ = F.weight d x ^ F.copies * 1 := (mul_one _).symm
      _ ≤ G x := Nat.mul_le_mul_left _ (list_pos _ F.neg deg)
      _ ≤ ∑ z, G z := single_le_sum (f:=G) (fun _ _ => Nat.zero_le _) (mem_univ x)
      _ = (∑ z, G z) * 1 := (mul_one _).symm
      _ ≤ F.right d := Nat.mul_le_mul_left _ sizes
  · simp only [Nat.eq_zero_of_le_zero (le_of_not_gt positive),copies,pow_succ,mul_zero,Nat.zero_le]

/-- An integer majorant of the support indicator controls the loss from
    identifying independent copies. For equal tags use the A multiplicities. -/
theorem row_bound (a : (I → D) → ℕ) (cover : ∀ x, 0 < F.weight d x → 0 < a x) :
    F.left d ≤ (∑ x, a x)^F.copies * F.right d := by
  rcases isEmpty_or_nonempty (I → D) with empty|inh
  · simp [left,copies]
  obtain ⟨x,_,mx⟩ := exists_max_image univ (F.weight d) univ_nonempty
  have point (y : I → D) : F.weight d y ≤ a y * F.weight d x := by
    by_cases pos : 0 < F.weight d y
    · exact (mx y (mem_univ y)).trans ((one_mul _).symm.le.trans
        (Nat.mul_le_mul_right _ (cover y pos)))
    exact (le_of_not_gt pos).trans (Nat.zero_le _)
  calc
    _ ≤ (∑ y, a y * F.weight d x)^F.copies :=
      Nat.pow_le_pow_left (sum_le_sum (fun y _ => point y)) _
    _ = (∑ y, a y)^F.copies * F.weight d x ^ F.copies := by rw [← sum_mul,mul_pow]
    _ ≤ _ := Nat.mul_le_mul_left _ (F.single_row d x)

theorem two_tags (gap : 2 * F.right d < F.left d) : ∃ t b : D, t ≠ b := by
  by_contra! h
  letI : Subsingleton D := ⟨h⟩
  have one : (∑ _x : I → D, (1:ℕ)) ≤ 1 := by
    simp only [sum_const,card_univ,smul_eq_mul,mul_one]
    exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  have bound := F.row_bound d (fun _ => 1) (fun _ _ => Nat.zero_lt_one)
  have e := bound.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left one F.copies))
  rw [one_pow,one_mul] at e
  omega

variable (m : MarkDB I D)

omit [Fintype I] in
theorem MarkDB.off_diagonal {t b : D} (ne : t ≠ b) :
    2 * (m.F t * m.F b) ≤ m.squares := by
  have arith : 2 * (m.F t * m.F b) ≤ m.F t ^ 2 + m.F b ^ 2 := by
    have e : (2:ℤ) * ((m.F t : ℤ) * (m.F b : ℤ)) ≤ (m.F t : ℤ)^2 + (m.F b : ℤ)^2 := by
      nlinarith [sq_nonneg ((m.F t : ℤ) - (m.F b : ℤ))]
    exact_mod_cast e
  calc
    _ ≤ ∑ r ∈ ({t,b} : Finset D), m.F r ^ 2 := by simpa [ne] using arith
    _ ≤ m.squares := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem mark_compare (pairs : ∀ t, F.left (m.slice t) ≤ 2 * F.right (m.slice t)) :
    F.markLeft m ≤ F.markRight m := by
  apply sum_le_sum; intro t _; apply sum_le_sum; intro b _
  by_cases emp : m.u b = 0
  · simp [emp]
  have core : m.F t * m.F b * F.left (m.slice t) ≤
      m.squares * m.u b ^ F.copies * F.right (m.slice t) := by
    by_cases ne : t = b
    · subst b
      have diag : m.F t * m.F t ≤ m.squares := by
        rw [← pow_two]
        exact single_le_sum (f:=fun r => m.F r ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ t)
      rw [mul_assoc m.squares]
      exact Nat.mul_le_mul diag (F.row_bound (m.slice t) (m.A t) (F.a_positive (m.slice t)))
    · have unit : 1 ≤ m.u b ^ F.copies := pow_pos (Nat.pos_of_ne_zero emp) _
      calc
        _ ≤ m.F t * m.F b * (2 * F.right (m.slice t)) := Nat.mul_le_mul_left _ (pairs t)
        _ = 2 * (m.F t * m.F b) * 1 * F.right (m.slice t) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (m.off_diagonal ne) unit)
  simpa only [mul_assoc] using Nat.mul_le_mul_left (m.L t b * m.u b) core

/-- Strict noncontainment forces a factor strictly larger than two in one
    star slice. A zero `u` gives no contribution on either side. -/
theorem mark_extract (bad : F.markRight m < F.markLeft m) :
    ∃ t, 2 * F.right (m.slice t) < F.left (m.slice t) := by
  by_contra! h
  exact not_lt_of_ge (F.mark_compare m h) bad

#print axioms row_bound
#print axioms two_tags
#print axioms mark_extract
end
end Bag.Form
