import Bag.Star

/- One leading tag on A, shared untagged B symbols, one binary relation
   L and one unary F. All sums and powers below are unnormalised counts. -/
namespace Bag.Form
open Finset
open scoped Classical
noncomputable section

structure MarkDB (I D : Type) where
  A : D → (I → D) → ℕ
  B : (S : Finset I) → (↥S → D) → ℕ
  L : D → D → ℕ
  F : D → ℕ

variable {I D : Type} [Fintype I] [Fintype D]

namespace MarkDB
variable (m : MarkDB I D)

def IsSet := (∀ t x, m.A t x ≤ 1) ∧ (∀ S x, m.B S x ≤ 1) ∧
    (∀ t d, m.L t d ≤ 1) ∧ ∀ r, m.F r ≤ 1

def slice (t : D) : DB I D := ⟨m.A t,m.B⟩
def u (d : D) := ∑ x, m.A d x
def squares := ∑ r, m.F r ^ 2
end MarkDB

variable (F : Form I) (m : MarkDB I D)

def markLeft := ∑ t, ∑ d, m.L t d * m.u d * m.F t * m.F d * F.left (m.slice t)
def markRight := ∑ t, ∑ d,
  m.L t d * m.u d * m.squares * m.u d ^ F.copies * F.right (m.slice t)

def MarkBag := ∀ (D : Type) [Fintype D] (m : MarkDB I D), F.markLeft m ≤ F.markRight m
def MarkSetInput := ∀ (D : Type) [Fintype D] (m : MarkDB I D),
  m.IsSet → F.markLeft m ≤ F.markRight m

/- Import Bag.MarkBound for:
   mark_gap (F : Form I) (m : MarkDB I D) (h : F.markRight m < F.markLeft m) :
      ∃ (s : Sample) (x : I → s.Var), (∀ i, H (x i) ≤ Real.log (Fintype.card D : ℝ)) ∧
        Real.log 2 < evalList x F.neg - evalList x F.pos
   mark_sound (F : Form I) (h : F.Entropic) : F.MarkBag
   mark_counter (F : Form I) (d : DB I D) (hd : d.IsSet) (gap : 2 * F.right d < F.left d) :
      ∃ m : MarkDB I D, m.IsSet ∧ F.markRight m < F.markLeft m
-/

end
end Bag.Form
