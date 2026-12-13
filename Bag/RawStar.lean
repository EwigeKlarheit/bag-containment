import Bag.RawDB

/- Expanded star queries, with no arithmetic operators in their bodies.
   Only columns and atom occurrences are copied. -/
namespace Bag.Raw
open Form Finset
open scoped Classical
noncomputable section
variable {I D : Type} [Fintype I] [Fintype D] (F : Form I)

def anchor : Open (ar (I:=I)) I := Open.fixed (base F)

def left : CQ (ar (I:=I)) :=
  ((Open.fresh Empty (base F)).power F.copies).close

def arms : Open (ar (I:=I)) I := Open.each singleA F.neg

def extras : Open (ar (I:=I)) I :=
  Open.each (fun S => Open.fresh I (singleB S)) F.pos

def right : CQ (ar (I:=I)) :=
  (((anchor F).power F.copies).join (arms F) |>.join (extras F)).close

variable (d : DB I D)

theorem eval_anchor (x : I → D) : (anchor F).eval (feed d) x = F.weight d x :=
  (Open.eval_fixed (feed d) (base F) x).trans (center_weight F d x)

theorem eval_arms (x : I → D) :
    (arms F).eval (feed d) x = (F.neg.map fun S => d.degree S x).prod := by
  rw [arms,Open.eval_each]; simp only [eval_singleA]

omit [Fintype I] in
theorem eval_extras (x : I → D) :
    (extras F).eval (feed d) x = (F.pos.map d.size).prod := by
  rw [extras,Open.eval_each]; simp only [Open.eval_fresh,eval_singleB]

theorem left_eval : (left F).eval (feed d) = F.left d := by
  rw [left,Open.eval_close,Fintype.sum_unique,Open.eval_power,Open.eval_fresh,eval_base]
  rfl

theorem right_eval : (right F).eval (feed d) = F.right d := by
  rw [right,Open.eval_close,Form.right,sum_mul]
  exact sum_congr rfl (fun x _ => by
    rw [Open.eval_join,Open.eval_join,Open.eval_power,eval_anchor,eval_arms,eval_extras])

/-- These are genuine full-signature containment equivalences. Every raw
    input is exactly the encoding of its decoded database. -/
theorem bag_iff : (left F).Bag (right F) ↔ F.Bag := by
  constructor
  · intro raw D _ d
    rw [← left_eval,← right_eval]
    exact raw D (feed d)
  · intro star D _ d
    rw [← feed_decode d,left_eval,right_eval]
    exact star D (decode d)

theorem set_iff : (left F).SetInput (right F) ↔ F.SetInput := by
  constructor
  · intro raw D _ d hd
    rw [← left_eval,← right_eval]
    exact raw D (feed d) ((feed_set d).mpr hd)
  · intro star D _ d hd
    rw [← feed_decode d,left_eval,right_eval]
    exact star D (decode d) ((feed_set _).mp (by rw [feed_decode]; exact hd))

#print axioms left_eval
#print axioms right_eval
#print axioms bag_iff
#print axioms set_iff
end
end Bag.Raw
