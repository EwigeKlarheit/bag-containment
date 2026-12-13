import Bag.EffectiveWidthRow
import Bag.EffectiveWidthSlot
import Bag.EffectiveWidthForest
import Bag.EffectiveWidthCorridor
import Bag.EffectiveWidthJ

/- Uniform constants for both sides of the fixed-block reduction. -/
namespace Bag.Raw.Width
open Finset
noncomputable section
variable {R S V : Type} {a : R → Type} {b : S → Type}

theorem Path.mono {l : Body a V} {k d : ℕ} (h : Path l k) (le : k ≤ d) : Path l d := by
  obtain ⟨B,w,r⟩ := h
  exact ⟨B,fun i => (w i).trans (Nat.succ_le_succ le),r⟩

def footprint [Fintype R] (G : Gadget.Family a b) :=
  univ.sup fun r => Fintype.card (G r).Y

theorem fixed_expand [Fintype R] (G : Gadget.Family a b) (q : CQ a) {k : ℕ}
    (h : Path q.body k) : Path (Gadget.expand G q).body (k + footprint G) :=
  path_expand G q k _ h (fun r => le_sup (f:=fun r => Fintype.card (G r).Y) (mem_univ r))

end
end Bag.Raw.Width

namespace Bag.Effective.Mesh.Grid
open Raw Reg
open scoped Classical
noncomputable section

variable (c : Block) (n : ℕ) {W : Type} (b : Plan (Col (dims c n)) W)
  (idx : List (Col (dims c n)) → ℕ) (π : W → Finset (Col (dims c n)))

def columnWidth (c : Block) := (width c + 1) * 3

def leftWidth (c : Block) :=
  columnWidth c + capacity (columnWidth c) (Slide.lettersBound c) + 4

def fixedWidth (c : Block) := max (leftWidth c) 6

def slotWindow
    (pos : b.pos = (trim (encodeTerms c n)).1.map (List.map (read (dims c n))))
    (neg : b.neg = (trim (encodeTerms c n)).2.map (List.map (read (dims c n)))) :
    Window b (columnWidth c) (Slide.lettersBound c) where
  bag := Slide.bag (dims c n)
  bound := Slide.bound _
  span := Slide.span _
  all := fun i => ⟨i.2.val,(Slide.mem _ _ _).mpr (.inr (.inl rfl))⟩
  locate := by
    intro l hl
    rw [pos,neg,List.mem_append,List.mem_map,List.mem_map] at hl
    have ex : ∃ s, (s ∈ (trim (encodeTerms c n)).1 ∨ s ∈ (trim (encodeTerms c n)).2) ∧
        s.map (read (dims c n)) = l := by
      rcases hl with ⟨s,hs,e⟩|⟨s,hs,e⟩
      · exact ⟨s,.inl hs,e⟩
      · exact ⟨s,.inr hs,e⟩
    obtain ⟨s,hs,rfl⟩ := ex
    obtain ⟨le,t,ht⟩ := Slide.formula c n s hs
    refine ⟨by rw [List.length_map]; exact le,t,?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact ht j hj

theorem path_lhs [Fintype W]
    (view : Views b π) (full : Full b)
    (pos : b.pos = (trim (encodeTerms c n)).1.map (List.map (read (dims c n))))
    (neg : b.neg = (trim (encodeTerms c n)).2.map (List.map (read (dims c n)))) :
    Width.Path (lhs b idx).body (leftWidth c) :=
  (slotWindow c n b pos neg).left π view full idx

theorem path_both [Fintype W]
    (view : Views b π) (full : Full b)
    (pos : b.pos = (trim (encodeTerms c n)).1.map (List.map (read (dims c n))))
    (neg : b.neg = (trim (encodeTerms c n)).2.map (List.map (read (dims c n)))) :
    Width.Path (lhs b idx).body (fixedWidth c) ∧ Width.Path (rhs b idx).body (fixedWidth c) :=
  ⟨(path_lhs c n b idx π view full pos neg).mono (le_max_left _ _),
   (path_rhs b idx).mono (le_max_right _ _)⟩

#print axioms Width.fixed_expand
#print axioms Width.join_expand
#print axioms Width.tree_corridor
#print axioms J.path_bright
#print axioms path_lhs
#print axioms path_rhs
#print axioms path_both
end
end Bag.Effective.Mesh.Grid
