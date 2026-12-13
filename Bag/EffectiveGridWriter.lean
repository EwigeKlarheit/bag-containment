import Bag.EffectiveGridRow
import Bag.EffectiveGridArms

/- Primitive-recursive serialization of both source CQs. In particular
   this is a total writer on numerical sheets, including malformed ones.
   Tag equations are used only in its correctness theorem. -/
namespace Bag.Effective.Mesh.Grid
open Raw Printer
open Flat (Names Piece Term prints front bury join)
open scoped Classical
noncomputable section
variable {I W : Type}

def writeL (s : Sheet) : Flat.Code :=
  let u := Flat.seqn 3
  Flat.close (Flat.names u) (Printer.head u (mark 0 1 2)
    (join (join (join (diagText u 1 s.1.length)
      (fixed u (single (factor 2 0)))) (fixed u (single (factor 2 1))))
      (pw (rowText s) (s.2.2.length + 1))))

def writeR (s : Sheet) : Flat.Code :=
  let u := Flat.seqn 3
  let d := diagText u 1 s.1.length
  Flat.close (Flat.names u) (Printer.head u (mark 0 1 2)
    (join (join (join d (fixed u (rSquare 2))) (pw d (s.2.2.length + 1)))
      (rightText u 0 s)))

theorem pr_writeL : Primrec writeL :=
  Flat.pr_close.comp (Primrec.const _) ((pr_head _ _).comp
    (Flat.pr_join.comp
      (Flat.pr_join.comp
        (Flat.pr_join.comp ((pr_diagText _ _).comp (Primrec.list_length.comp Primrec.fst))
          (Primrec.const _)) (Primrec.const _))
      (pr_pw.comp pr_rowText pr_copies)))

theorem pr_writeR : Primrec writeR := by
  have d : Primrec (fun s : Sheet => diagText (Flat.seqn 3) 1 s.1.length) :=
    (pr_diagText _ _).comp (Primrec.list_length.comp Primrec.fst)
  exact Flat.pr_close.comp (Primrec.const _) ((pr_head _ _).comp
    (Flat.pr_join.comp
      (Flat.pr_join.comp (Flat.pr_join.comp d (Primrec.const _)) (pr_pw.comp d pr_copies))
      (pr_rightText _ _)))

variable (b : Plan I W) (f : I → ℕ) (h : Tags b f)
include h

theorem writeL_eq [Fintype W] :
    ∃ v, writeL (input b f) = Flat.code schema (lhs b (idx b)) v := by
  have len : (input b f).2.2.length + 1 = b.copies := by simp [input,Plan.copies]
  unfold writeL
  rw [len]
  exact (head_ok _ ((((diag_ok _ _ b f).join (fixed_ok _ _)).join (fixed_ok _ _)).join
    (pw_ok (row_ok b f h) _))).close

theorem writeR_eq :
    ∃ v, writeR (input b f) = Flat.code schema (rhs b (idx b)) v := by
  have len : (input b f).2.2.length + 1 = b.copies := by simp [input,Plan.copies]
  unfold writeR
  rw [len]
  have d := diag_ok (Flat.seqn 3) 1 b f
  exact (head_ok _ (((d.join (fixed_ok _ _)).join (pw_ok d _)).join
    (right_ok _ _ b f h))).close

#print axioms writeL_eq
#print axioms writeR_eq
#print axioms pr_writeL
#print axioms pr_writeR
end
end Bag.Effective.Mesh.Grid
