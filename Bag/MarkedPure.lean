import Bag.Pure
import Bag.Size
import Bag.MarkedRawBound
import Bag.MarkedRawSafe
import Bag.RawMarkedAlpha
import Bag.RawRegular
import Bag.RawCount

namespace Bag
noncomputable section
open Raw

def Raw.CQ.Standard {R : Type} {ar : R → Type} (q : CQ ar) :=
  q.Safe ∧ q.Positive ∧ q.Regular ∧ q.Alpha

variable {σ : Type} [Fintype σ] (prog : σ → Ins σ) (s : σ)

theorem standard :
    (left (compile prog s)).Standard ∧ (right (compile prog s)).Standard :=
  ⟨⟨safe_left _,positive_left _ (supports prog s),regular_left _,alpha_left _⟩,
   ⟨safe_right _,positive_right _ (supports prog s),regular_right _,alpha_right _⟩⟩

def q (prog : σ → Ins σ) (s : σ) := Marked.left (compile prog s)
def p (prog : σ → Ins σ) (s : σ) := Marked.right (compile prog s)

theorem marked_standard : (q prog s).Standard ∧ (p prog s).Standard :=
  ⟨⟨Marked.safe_left _,Marked.positive_left _ (supports prog s),
    Marked.regular_left _,Marked.alpha_left _⟩,
   ⟨Marked.safe_right _,Marked.positive_right _ (supports prog s),
    Marked.regular_right _,Marked.alpha_right _⟩⟩

theorem marked_pure_bag : (q prog s).Bag (p prog s) ↔ ¬ Stops prog s :=
  (Marked.bag_iff _).trans (marked_bag prog s)

theorem marked_pure_set : (q prog s).SetInput (p prog s) ↔ ¬ Stops prog s :=
  (Marked.set_iff _).trans (marked_set prog s)

/-- The same lower bound for raw natural-number input tables. -/
theorem marked_pure_lower (n : ℕ) (h : ∀ k < n, (machine prog s).fires k)
    {D : Type} [Fintype D] (d : Input (Marked.ar (I:=Letter (St σ))) D)
    (bad : (p prog s).eval d < (q prog s).eval d) :
    floorSize n < Fintype.card D := by
  apply lower_domain prog s n h (Marked.decode d)
  rwa [← Marked.right_decode,← Marked.left_decode]

#print axioms standard
#print axioms marked_standard
#print axioms marked_pure_bag
#print axioms marked_pure_set
#print axioms marked_pure_lower
end
end Bag
