import Bag.MarkRows
import Bag.StarSound

namespace Bag.Form
open Finset Real
open scoped Classical
noncomputable section
variable {I D : Type} [Fintype I] [Fintype D]

namespace MarkDB
variable (d : DB I D) (t b : D)

/-- The leading tag is a separate column. Thus two existing domain elements
    suffice, even if both also occur in the untagged database. -/
def lift : MarkDB I D where
  A r x := if r = t then d.A x else if r = b ∧ x = (fun _ => b) then 1 else 0
  B := d.B
  L r c := if r = t ∧ c = b then 1 else 0
  F r := if r = t ∨ r = b then 1 else 0

omit [Fintype D] in
theorem lift_set (hd : d.IsSet) : (lift d t b).IsSet := by
  refine ⟨fun r x => ?_,hd.2,fun r c => ?_,fun r => ?_⟩
  · by_cases e : r = t
    · simpa only [lift,if_pos e] using hd.1 x
    simp only [lift,if_neg e]; split <;> decide
  · simp only [lift]; split <;> decide
  · simp only [lift]; split <;> decide

omit [Fintype D] in
theorem lift_slice : (lift d t b).slice t = d := by simp [slice,lift]

theorem lift_u (ne : t ≠ b) : (lift d t b).u b = 1 := by simp [u,lift,ne.symm]

theorem lift_squares (ne : t ≠ b) : (lift d t b).squares = 2 := by
  calc
    _ = ∑ r ∈ ({t,b} : Finset D), (lift d t b).F r ^ 2 := by
      symm
      apply sum_subset (subset_univ _)
      intro r _ h
      simp only [mem_insert,mem_singleton] at h
      simp [lift,h]
    _ = 2 := by
      rw [sum_insert (show t ∉ ({b} : Finset D) by simpa using ne),sum_singleton]
      simp [lift]

variable (F : Form I)

theorem lift_left (ne : t ≠ b) : F.markLeft (lift d t b) = F.left d := by
  rw [markLeft,sum_eq_single t]
  · rw [sum_eq_single b]
    · rw [lift_slice,lift_u d t b ne]; simp [lift]
    · intro r _ h; simp [lift,h]
    · simp
  · intro r _ h; simp [lift,h]
  · simp

theorem lift_right (ne : t ≠ b) : F.markRight (lift d t b) = 2 * F.right d := by
  rw [markRight,sum_eq_single t]
  · rw [sum_eq_single b]
    · rw [lift_slice,lift_u d t b ne,lift_squares d t b ne]; simp [lift]
    · intro r _ h; simp [lift,h]
    · simp
  · intro r _ h; simp [lift,h]
  · simp

end MarkDB

variable (F : Form I)

theorem mark_exact (d : DB I D) (gap : 2 * F.right d < F.left d) :
    ∃ m : MarkDB I D, (d.IsSet → m.IsSet) ∧ F.markLeft m = F.left d ∧
      F.markRight m = 2 * F.right d := by
  obtain ⟨t,b,ne⟩ := F.two_tags d gap
  exact ⟨MarkDB.lift d t b,MarkDB.lift_set d t b,
    MarkDB.lift_left d t b F ne,MarkDB.lift_right d t b F ne⟩

/-- Transfer set counterexamples without introducing new domain elements. -/
theorem mark_counter (d : DB I D) (hd : d.IsSet) (gap : 2 * F.right d < F.left d) :
    ∃ m : MarkDB I D, m.IsSet ∧ F.markRight m < F.markLeft m := by
  obtain ⟨m,s,l,r⟩ := F.mark_exact d gap
  exact ⟨m,s hd,by rwa [l,r]⟩

/-- Equivalent strict failure at every domain size, with unrestricted bags. -/
theorem mark_bag_iff (D : Type) [Fintype D] :
    (∃ m : MarkDB I D, F.markRight m < F.markLeft m) ↔
      ∃ d : DB I D, 2 * F.right d < F.left d := by
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨t,e⟩ := F.mark_extract m h
    exact ⟨m.slice t,e⟩
  · rintro ⟨d,h⟩
    obtain ⟨m,_,l,r⟩ := F.mark_exact d h
    exact ⟨m,by rwa [l,r]⟩

/-- The same equivalence holds with both databases required to be sets. -/
theorem mark_set_iff (D : Type) [Fintype D] :
    (∃ m : MarkDB I D, m.IsSet ∧ F.markRight m < F.markLeft m) ↔
      ∃ d : DB I D, d.IsSet ∧ 2 * F.right d < F.left d := by
  constructor
  · rintro ⟨m,hm,h⟩
    obtain ⟨t,e⟩ := F.mark_extract m h
    exact ⟨m.slice t,⟨hm.1 t,hm.2.1⟩,e⟩
  · rintro ⟨d,hd,h⟩
    exact F.mark_counter d hd h

/-- A counterexample gives a gap strictly larger than one bit, in a sample
    whose individual coordinates still take values in the given domain. -/
theorem mark_gap (m : MarkDB I D) (h : F.markRight m < F.markLeft m) :
    ∃ (s : Sample) (x : I → s.Var), (∀ i, H (x i) ≤ log (Fintype.card D : ℝ)) ∧
      log 2 < evalList x F.neg - evalList x F.pos := by
  obtain ⟨t,gt⟩ := F.mark_extract m h
  obtain ⟨p,s,y,cap⟩ := F.gap (m.slice t) ((Nat.zero_le _).trans_lt gt)
  have pr : 0 < (F.right (m.slice t) : ℝ) := by exact_mod_cast p
  have strict : log (2 * (F.right (m.slice t) : ℝ)) < log (F.left (m.slice t) : ℝ) :=
    log_lt_log (mul_pos (by norm_num) pr) (by exact_mod_cast gt)
  rw [log_mul (by norm_num) pr.ne'] at strict
  exact ⟨s,Forward.coords y,fun i => s.log_alphabet (fun j => y j i),
    (lt_sub_iff_add_lt.mpr strict).trans_le cap⟩

theorem mark_sound (h : F.Entropic) : F.MarkBag := by
  intro D fin m
  apply F.mark_compare
  intro t
  exact (F.sound h D (m.slice t)).trans (by omega)

#print axioms mark_exact
#print axioms mark_counter
#print axioms mark_bag_iff
#print axioms mark_set_iff
#print axioms mark_gap
#print axioms mark_sound
end
end Bag.Form
