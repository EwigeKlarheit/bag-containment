import Bag.EffectiveGridWriter
import Bag.EffectiveGridConnect
import Bag.EffectiveGridForest
import Bag.EffectiveFiberPlanPrim
import Bag.EffectiveMeshLaw

/- Eliminate the dependent role types from the output of the fixed
   signature reduction. No well-formedness promise is needed on n. -/
namespace Bag.Effective.Mesh.Grid
open Raw Reg Reg.Control
open scoped Classical
noncomputable section

variable (c : Reg.Block) (n : ℕ)

def instanceOf := plan (dims c n) (trim (encodeTerms c n))
def LQ := lhs (instanceOf c n) (idx (instanceOf c n))
def RQ := rhs (instanceOf c n) (idx (instanceOf c n))

def send : Flat.Pair :=
  let s := input (instanceOf c n) (Flat.grid (dims c n)).tag
  (0,writeL s,writeR s)

theorem pr_send : Primrec (send c) := by
  have d : Primrec (dims c) := (Primrec.const (width c)).pair Primrec.id
  have s := pr_plan_input.comp d (pr_trim.comp (pr_encodeTerms c))
  exact (Primrec.const 0).pair ((pr_writeL.comp s).pair (pr_writeR.comp s))

theorem send_code :
    ∃ x y, send c n =
      (0,Flat.code schema (LQ c n) x, Flat.code schema (RQ c n) y) := by
  obtain ⟨x,hx⟩ := writeL_eq (instanceOf c n) _ (plan_tags _ _)
  obtain ⟨y,hy⟩ := writeR_eq (instanceOf c n) _ (plan_tags _ _)
  exact ⟨x,y,Prod.ext rfl (Prod.ext hx hy)⟩

theorem send_law :
    (LQ c n).Bag (RQ c n) ↔ ¬Stops (code c n) (beginAt c n) :=
  law c n (instanceOf c n) _ (plan_views _ _) (plan_form _ _)

theorem send_floor (t : ℕ) (h : Long c n t) {D : Type} [Fintype D]
    (d : Raw.Input ar D) (bad : (RQ c n).eval d < (LQ c n).eval d) :
    floorSize t < Fintype.card D :=
  time_floor c n (instanceOf c n) (plan_form _ _) t h d bad

theorem regular_LQ : (LQ c n).Regular := regular_lhs _ _ (plan_proper _ _)
theorem regular_RQ : (RQ c n).Regular := regular_rhs _ _
theorem safe_LQ : (LQ c n).Safe := safe_lhs _ _
theorem safe_RQ : (RQ c n).Safe := safe_rhs _ _
theorem connected_LQ : Triple.Connected (LQ c n).body := connected_lhs _ _
theorem connected_RQ : Triple.Connected (RQ c n).body := connected_rhs _ _
theorem join_RQ : Width.Join (RQ c n).body layout.x layout.y layout.z 4 := join_rhs _ _

#print axioms pr_send
#print axioms send_code
#print axioms send_law
#print axioms send_floor
#print axioms regular_LQ
#print axioms regular_RQ
#print axioms safe_LQ
#print axioms safe_RQ
#print axioms connected_LQ
#print axioms connected_RQ
#print axioms join_RQ
end
end Bag.Effective.Mesh.Grid
