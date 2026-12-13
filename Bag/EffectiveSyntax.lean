import Bag.EffectiveScore
import Bag.MarkedPure

namespace Bag.Effective
open Raw
open scoped Classical
noncomputable section

/-- All constructors operate on variables and atoms; no numerical
    operators and no reference to programs or entropy in the decoder. -/
def atom (d : Index) : Option Support → Atom (ar (I:=Col d)) (Col d)
  | none => full
  | some a => part (support d a)

def row (d : Index) (r : Row) : CQ (ar (I:=Col d)) where
  V := Col d
  body := r.map (atom d)

def leftRows (d : Index) (L : Rows) : CQ (ar (I:=Col d)) :=
  (Open.each (fun r => Open.fresh Empty (row d r)) L).close

def rightRows (d : Index) (L : Rows) (A B : Terms) : CQ (ar (I:=Col d)) :=
  (((Open.each (fun r => Open.fixed (row d r)) L).join
    (Open.each singleA (A.map (support d)))).join
    (Open.each (fun S => Open.fresh (Col d) (singleB S)) (B.map (support d)))).close

def lhs (z : Syntax) := leftRows z.1 z.2.1
def rhs (z : Syntax) := rightRows z.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
def bagBag (z : Syntax) : Prop := (lhs z).Bag (rhs z)
def bagSet (z : Syntax) : Prop := (lhs z).SetInput (rhs z)
def valid (z : Syntax) : Prop := (lhs z).Standard ∧ (rhs z).Standard

theorem each_copies {α R P : Type} {a : R → Type}
    (f : α → Open a P) (r : α) (n : ℕ) :
    Open.each f (List.replicate n r) = (f r).power n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,Open.each,ih,Open.power]

theorem row_base (d : Index) (w : Sides) :
    row d (none :: w.1.map some) = base (decode d w) := by
  simp only [row,List.map_cons,List.map_map,base,center,decode]
  rfl

theorem lhs_emit (d : Index) (w : Sides) :
    lhs (emit d w) = Raw.left (decode d w) := by
  unfold lhs emit leftRows
  dsimp only
  rw [each_copies]
  unfold Raw.left Form.copies
  rw [row_base]
  simp only [decode,List.length_map]

theorem rhs_emit (d : Index) (w : Sides) :
    rhs (emit d w) = Raw.right (decode d w) := by
  unfold rhs emit rightRows
  dsimp only
  rw [each_copies]
  unfold Raw.right Form.copies anchor
  have h : Open.fixed (row d (none :: w.1.map some)) = (anchor (decode d w)) := by
    unfold anchor Open.fixed
    simp only [row,List.map_cons,List.map_map,base,center,decode]
    rfl
  rw [h]
  simp only [decode,List.length_map,arms,extras,anchor]

theorem bagBag_emit (d : Index) (w : Sides) :
    bagBag (emit d w) ↔ (decode d w).Bag := by
  rw [bagBag,lhs_emit,rhs_emit]
  exact Raw.bag_iff _

theorem bagSet_emit (d : Index) (w : Sides) :
    bagSet (emit d w) ↔ (decode d w).SetInput := by
  rw [bagSet,lhs_emit,rhs_emit]
  exact Raw.set_iff _

theorem valid_emit (d : Index) (w : Sides) : valid (emit d (trim w)) := by
  rw [valid,lhs_emit,rhs_emit,decode_trim]
  have hp := Form.trim_nonempty (decode d w)
  exact ⟨⟨safe_left _,positive_left _ hp,regular_left _,alpha_left _⟩,
    ⟨safe_right _,positive_right _ hp,regular_right _,alpha_right _⟩⟩

#print axioms valid_emit
#print axioms bagBag_emit
#print axioms bagSet_emit
end
end Bag.Effective

