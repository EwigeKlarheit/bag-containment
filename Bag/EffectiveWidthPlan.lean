import Bag.EffectiveWidthFinal
import Bag.EffectiveFiberPlan
import Bag.EffectiveGridForest
import Bag.EffectiveGridConnect

namespace Bag.Effective.Mesh.Grid
open Raw Reg
open scoped Classical
noncomputable section

abbrev hardPlan (c : Block) (n : ℕ) := plan (dims c n) (trim (encodeTerms c n))

theorem path_plan (c : Block) (n : ℕ) (idx : List (Col (dims c n)) → ℕ) :
    Width.Path (lhs (hardPlan c n) idx).body (fixedWidth c) ∧
    Width.Path (rhs (hardPlan c n) idx).body (fixedWidth c) :=
  path_both c n _ _ (view _ _) (plan_views _ _) (plan_cover _ _) rfl rfl

theorem tree_rhs {I U : Type} (m : Corridor.Layout ar) (b : Plan I U) (idx : List I → ℕ) :
    Width.TreeWidth (Gadget.expand (Corridor.branch m) (rhs b idx)).body 2 :=
  Width.tree_corridor m _ _ _ _ 4 (join_rhs b idx) (safe_rhs b idx)

theorem path_binary (m : Corridor.Layout ar) (c : Block) (n : ℕ)
    (idx : List (Col (dims c n)) → ℕ) :
    Width.Path (Gadget.expand (Corridor.branch m) (lhs (hardPlan c n) idx)).body
      (fixedWidth c + Width.footprint (Corridor.branch m)) ∧
    Width.Path (Gadget.expand (Corridor.branch m) (rhs (hardPlan c n) idx)).body
      (fixedWidth c + Width.footprint (Corridor.branch m)) :=
  ⟨Width.fixed_expand _ _ (path_plan c n idx).1,
   Width.fixed_expand _ _ (path_plan c n idx).2⟩

#print axioms path_plan
#print axioms path_binary
#print axioms tree_rhs
end
end Bag.Effective.Mesh.Grid
