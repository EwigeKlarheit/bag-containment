import Bag.MarkedRawEval
import Bag.MarkBound

/- Exact same-domain preservation, separating the statement for arbitrary
   multiplicities from the one for set databases. -/
namespace Bag.Raw.Marked
open Form Finset Real
open scoped Classical
noncomputable section
variable {I D : Type} [Fintype I] [Fintype D] (F : Form I)

omit [Fintype I] [Fintype D] in
theorem decode_set (d : Input (ar (I:=I)) D) : (decode d).IsSet ↔ IsSet d := by
  rw [← feed_set,feed_decode]

theorem left_decode (d : Input (ar (I:=I)) D) : (left F).eval d = F.markLeft (decode d) := by
  rw [← left_eval,feed_decode]

theorem right_decode (d : Input (ar (I:=I)) D) : (right F).eval d = F.markRight (decode d) := by
  rw [← right_eval,feed_decode]

theorem bag_fail_iff (D : Type) [Fintype D] :
    (∃ d : Input (ar (I:=I)) D, (right F).eval d < (left F).eval d) ↔
      ∃ m : MarkDB I D, F.markRight m < F.markLeft m := by
  constructor
  · rintro ⟨d,h⟩
    rw [left_decode,right_decode] at h
    exact ⟨decode d,h⟩
  · rintro ⟨m,h⟩
    exact ⟨feed m,by rwa [left_eval,right_eval]⟩

theorem set_fail_iff (D : Type) [Fintype D] :
    (∃ d : Input (ar (I:=I)) D, IsSet d ∧ (right F).eval d < (left F).eval d) ↔
      ∃ m : MarkDB I D, m.IsSet ∧ F.markRight m < F.markLeft m := by
  constructor
  · rintro ⟨d,hd,h⟩
    rw [left_decode,right_decode] at h
    exact ⟨decode d,(decode_set d).mpr hd,h⟩
  · rintro ⟨m,hm,h⟩
    exact ⟨feed m,(feed_set m).mpr hm,by rwa [left_eval,right_eval]⟩

theorem star_bag_fail_iff (D : Type) [Fintype D] :
    (∃ d : Input (ar (I:=I)) D, (right F).eval d < (left F).eval d) ↔
      ∃ d : DB I D, 2 * F.right d < F.left d :=
  (bag_fail_iff F D).trans (F.mark_bag_iff D)

theorem star_set_fail_iff (D : Type) [Fintype D] :
    (∃ d : Input (ar (I:=I)) D, IsSet d ∧ (right F).eval d < (left F).eval d) ↔
      ∃ d : DB I D, d.IsSet ∧ 2 * F.right d < F.left d :=
  (set_fail_iff F D).trans (F.mark_set_iff D)

theorem bag_iff : (left F).Bag (right F) ↔ F.MarkBag := by
  constructor
  · intro law D _ m
    rw [← left_eval,← right_eval]
    exact law D (feed m)
  · intro law D _ d
    rw [left_decode,right_decode]
    exact law D (decode d)

theorem set_iff : (left F).SetInput (right F) ↔ F.MarkSetInput := by
  constructor
  · intro law D _ m hm
    rw [← left_eval,← right_eval]
    exact law D (feed m) ((feed_set m).mpr hm)
  · intro law D _ d hd
    rw [left_decode,right_decode]
    exact law D (decode d) ((decode_set d).mpr hd)

theorem gap (d : Input (ar (I:=I)) D) (h : (right F).eval d < (left F).eval d) :
    ∃ (s : Sample) (x : I → s.Var), (∀ i, H (x i) ≤ log (Fintype.card D : ℝ)) ∧
      log 2 < evalList x F.neg - evalList x F.pos := by
  rw [left_decode,right_decode] at h
  exact F.mark_gap (decode d) h

#print axioms star_bag_fail_iff
#print axioms star_set_fail_iff
#print axioms bag_iff
#print axioms set_iff
#print axioms gap
end
end Bag.Raw.Marked
