import Bag.EffectiveGrid
import Bag.EffectiveMeshBase

/- Literal summand comparisons, independent of entropy. In a diagonal
   marked term all copies of a positive row may be identified. -/
namespace Bag.Effective.Mesh
open Finset
open scoped Classical
noncomputable section

private theorem term_le {A : Type} [Fintype A] (f : A → ℕ) (x : A) :
    f x ≤ ∑ i, f i :=
  single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ x)

private theorem list_power {A : Type} (f : A → ℕ) (n : ℕ) (l : List A)
    (h : ∀ i, f i ≤ n) : (l.map f).prod ≤ n ^ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (h i) ih

private theorem power_list {A : Type} (f g : A → ℕ) (n : ℕ) (l : List A)
    (h : ∀ i ∈ l, f i ^ n ≤ g i) : (l.map f).prod ^ n ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,mul_pow,List.map_cons,List.prod_cons]
    exact Nat.mul_le_mul (h i (List.mem_cons_self ..)) (ih fun j hj => h j (List.mem_cons_of_mem i hj))

private theorem split_power {p q a b c : ℕ} (h : q ≤ p) (u : a ^ q ≤ b) (v : a ≤ c) :
    a ^ p ≤ b * c ^ (p-q) := by
  calc
    _ = a ^ q * a ^ (p-q) := by rw [← pow_add,Nat.add_sub_of_le h]
    _ ≤ _ := Nat.mul_le_mul u (Nat.pow_le_pow_left v _)

variable {I W D : Type} (b : Plan I W) (d : DB I D) [Fintype D]

theorem single_leaf (u : Assign W D) (l : List I) (hm : ∀ w, 0 < d.M u.1 (u.2 w)) :
    leaf b d u l ^ b.copies ≤ plus b d u.1 l := by
  let z := u.2 (b.node l)
  have hz : 0 < d.M u.1 z := hm _
  have hP : d.P l z ≤ ∑ x, d.M u.1 x * d.P l x :=
    (Nat.le_mul_of_pos_left _ hz).trans (term_le (fun x => d.M u.1 x * d.P l x) z)
  have hG (i : I) : d.G z (u.2 (b.atom i)) ≤ pull d u.1 :=
    (term_le (d.G z) _).trans ((Nat.le_mul_of_pos_left _ hz).trans
      (term_le (fun x => d.M u.1 x * ∑ y, d.G x y) z))
  rw [leaf,mul_pow,plus]
  exact Nat.mul_le_mul
    (split_power b.one ((pow_one _).le.trans (term_le (d.P l) z)) hP)
    (Nat.pow_le_pow_left (list_power _ _ l hG) _)

theorem single_tree (u : Assign W D) (l : List I) :
    tree b d u l ≤ (∑ x, d.B x) * push d u.1 ^ l.length := by
  induction l with
  | nil =>
    rw [tree,List.length_nil,pow_zero,mul_one]
    exact term_le d.B _
  | cons i l ih =>
    let x := u.2 (b.node l)
    let y := u.2 (b.atom i)
    let z := u.2 (b.node (i::l))
    let R (x y : D) := d.K u.1 x y * ∑ v, d.L x y v
    have k : d.K u.1 x y * d.L x y z ≤ R x y :=
      Nat.mul_le_mul_left _ (term_le (d.L x y) z)
    have h : R x y ≤ push d u.1 :=
      (term_le (R x) y).trans (term_le (fun t => ∑ w, R t w) x)
    rw [tree,List.length_cons,pow_succ',mul_left_comm (∑ x, d.B x)]
    exact Nat.mul_le_mul (k.trans h) ih

theorem single_twig (u : Assign W D) (l : List I) (mem : l ∈ b.neg) :
    twig b d u l ^ b.copies ≤ minus b d u.1 l := by
  let z := u.2 (b.node l)
  have k : d.N l u.1 z ^ 2 ≤ chain d u.1 l := by
    rw [sq]
    exact (Nat.mul_le_mul_left _ (term_le (fun x => d.N l x z) u.1)).trans
      (term_le (fun y => d.N l u.1 y * ∑ x, d.N l x y) z)
  rw [twig,mul_pow,minus]
  exact Nat.mul_le_mul (split_power (b.two mem) k (term_le (d.N l u.1) z))
    (Nat.pow_le_pow_left (single_tree b d u l) _)

theorem single_row (u : Assign W D) : row b d u ^ b.copies ≤ roots b d u.1 := by
  by_cases h : 0 < row b d u
  · have hm := (project b d u h).2.1
    rw [row,mul_pow,mul_pow,mul_pow,roots]
    exact Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (list_power _ _ b.names.seq
        (fun w => term_le (d.M u.1) (u.2 w))) _))
      (power_list _ _ _ _ (fun l _ => single_leaf b d u l hm)))
      (power_list _ _ _ _ (fun l mem => single_twig b d u l mem))
  · rw [Nat.eq_zero_of_not_pos h,zero_pow (Nat.ne_of_gt b.one)]
    exact Nat.zero_le _

variable [Fintype W]

theorem diagonal_bound : left b d ≤ diagonal b d ^ b.copies * right b d := by
  rw [left,← base_total]
  rcases isEmpty_or_nonempty (Assign W D) with empty | inh
  · simp [Plan.copies]
  obtain ⟨u,_,mx⟩ := exists_max_image univ (row b d) univ_nonempty
  have point (v : Assign W D) : row b d v ≤ base b d v.1 v.2 * row b d u := by
    by_cases h : 0 < row b d v
    · exact (mx v (mem_univ v)).trans (Nat.le_mul_of_pos_left _ (project b d v h).1)
    exact (le_of_not_gt h).trans (Nat.zero_le _)
  calc
    _ ≤ (∑ v : Assign W D, base b d v.1 v.2 * row b d u) ^ b.copies :=
      Nat.pow_le_pow_left (sum_le_sum fun v _ => point v) _
    _ = (∑ v : Assign W D, base b d v.1 v.2) ^ b.copies * row b d u ^ b.copies := by
      rw [← sum_mul,mul_pow]
    _ ≤ _ := Nat.mul_le_mul_left _ ((single_row b d u).trans (term_le (roots b d) u.1))

namespace Grid
open Raw

omit [Fintype W] in
theorem off_diag (f : D → ℕ) {t s : D} (ne : t ≠ s) :
    2 * (f t * f s) ≤ ∑ v, f v ^ 2 := by
  have a : 2 * (f t * f s) ≤ f t ^ 2 + f s ^ 2 := by
    have e : (2 : ℤ) * ((f t : ℤ) * (f s : ℤ)) ≤ (f t : ℤ)^2 + (f s : ℤ)^2 := by
      nlinarith [sq_nonneg ((f t : ℤ) - (f s : ℤ))]
    exact_mod_cast e
  calc
    _ ≤ ∑ v ∈ ({t,s} : Finset D), f v ^ 2 := by simpa [ne] using a
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

variable (idx : List I → ℕ) (d' : Input ar D)

/-- The mark either identifies two tags, where the diagonal estimate
    applies, or provides the two distinct square terms. -/
theorem mark_extract (bad : p b idx d' < q b idx d') :
    ∃ t, 2 * right b (slice idx d' t) < left b (slice idx d' t) := by
  by_contra! h
  apply not_lt_of_ge _ bad
  apply sum_le_sum; intro t _
  apply sum_le_sum; intro s _
  apply sum_le_sum; intro c _
  by_cases emp : diagonal b (slice idx d' s) = 0
  · simp [emp]
  let f (v : D) := d' .factor (pair c v)
  have core : f t * f s * left b (slice idx d' t) ≤
      (∑ v, f v ^ 2) * diagonal b (slice idx d' s) ^ b.copies * right b (slice idx d' t) := by
    by_cases e : t = s
    · subst s
      rw [mul_assoc (∑ v, f v ^ 2),← pow_two]
      exact Nat.mul_le_mul (term_le (fun v => f v ^ 2) t) (diagonal_bound b (slice idx d' t))
    · have unit : 1 ≤ diagonal b (slice idx d' s) ^ b.copies := pow_pos (Nat.pos_of_ne_zero emp) _
      calc
        _ ≤ f t * f s * (2 * right b (slice idx d' t)) := Nat.mul_le_mul_left _ (h t)
        _ = 2 * (f t * f s) * 1 * right b (slice idx d' t) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (off_diag f e) unit)
  simpa only [mul_assoc] using Nat.mul_le_mul_left
    (d' .mark (tri t s c) * diagonal b (slice idx d' s)) core

end Grid
#print axioms single_leaf
#print axioms single_tree
#print axioms single_twig
#print axioms single_row
#print axioms diagonal_bound
#print axioms Grid.mark_extract
end
end Bag.Effective.Mesh
