import Bag.Reduction
import Bag.RawSafe

namespace Bag
noncomputable section
open scoped Classical

theorem Form.trim_nonempty {I : Type} (F : Form I) :
    ∀ S ∈ F.trim.pos, S ≠ ∅ := by
  intro S h
  exact of_decide_eq_true (List.mem_filter.mp h).2

instance {σ : Type} : Nonempty (Letter σ) := ⟨.x 0⟩
variable {σ : Type} [Fintype σ] (prog : σ → Ins σ) (s : σ)

theorem supports : ∀ S ∈ (compile prog s).pos, S ≠ ∅ := Form.trim_nonempty _

open Raw

/-- Both output queries use all declared variables. Every relation
    occurring in either body has at least one argument. -/
theorem pure_syntax :
    (left (compile prog s)).Safe ∧ (right (compile prog s)).Safe ∧
    (left (compile prog s)).Positive ∧ (right (compile prog s)).Positive :=
  ⟨safe_left _,safe_right _,positive_left _ (supports prog s),positive_right _ (supports prog s)⟩

theorem pure_bag :
    (left (compile prog s)).Bag (right (compile prog s)) ↔ ¬ Stops prog s :=
  (bag_iff _).trans (star_bag prog s)

theorem pure_set :
    (left (compile prog s)).SetInput (right (compile prog s)) ↔ ¬ Stops prog s :=
  (set_iff _).trans (star_set prog s)

#print axioms pure_syntax
#print axioms pure_bag
#print axioms pure_set
end
end Bag
