import Bag.Seed
import Bag.Product

namespace Bag.Sample
/-- Every finite sample admits extension for any finite table of joins.
    The algebra is a limit of conditional entropies. -/
theorem extends_all (s : Sample) : s.Extends := by
  intro x N
  refine ⟨(startProfile x).closed N,(startProfile x).extract N,?_⟩
  intro t h
  exact ((startProfile x).recover N h).trans (original x t)

#print axioms extends_all
end Bag.Sample
