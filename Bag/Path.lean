import Bag.Edge
import Mathlib.Data.Fintype.Card

namespace Bag
variable {α : Type*} [SemilatticeSup α] [OrderBot α] [Info α]
variable {b : Frame α} {e d : ℝ} {a r u s : α} {A B : Arr α} {i j h k : Ix}

theorem freshIx (l : List Ix) (size : l.length < 8) : ∃ q : Ix, q ∉ l := by
  by_contra! p
  have eq : l.toFinset = Finset.univ := by ext x; simp [p x]
  have h := List.toFinset_card_le l
  rw [eq, Finset.card_univ, Fintype.card_fin] at h
  exact Nat.not_le.mpr size h

macro "incl" : tactic => `(tactic|
  solve_by_elim (config := {maxDepth := 22}) only [le_rfl, sup_le, le_sup_of_le_left, le_sup_of_le_right])

theorem cut₂ {s f g y u v : α} {S V Y W : ℝ}
    (m : Base b e) (p : Edge b e i h f) (q : Edge b e h j g)
    (l : S ≤ H s) (gen : C s u ≤ V) (hs : C s (f ⊔ g) ≤ d)
    (off : C u (b.out h) ≤ 0)
    (hy : C (y ⊔ v) u ≤ Y) (hw : C y (v ⊔ (f ⊔ g)) ≤ W) :
    C y (v ⊔ s) ≤ W + (b.D + 9*e - S + d + V) + Y := by
  have low := (p.rev.reveal m off).trans (c_mono (le_sup_left : f ≤ f ⊔ g))
  have t := shortcut (h_collect (p.high m) (q.high m)) low l gen hs hy hw
  linarith only [t]

theorem cut₂₀ {s f g y u : α} {S V Y W : ℝ}
    (m : Base b e) (p : Edge b e i h f) (q : Edge b e h j g)
    (l : S ≤ H s) (gen : C s u ≤ V) (hs : C s (f ⊔ g) ≤ d)
    (off : C u (b.out h) ≤ 0)
    (hy : C y u ≤ Y) (hw : C y (f ⊔ g) ≤ W) :
    C y s ≤ W + (b.D + 9*e - S + d + V) + Y := by
  have low := (p.rev.reveal m off).trans (c_mono (le_sup_left : f ≤ f ⊔ g))
  have t := shortcut₀ (h_collect (p.high m) (q.high m)) low l gen hs hy hw
  linarith only [t]

theorem high₂ (m : Base b e) (p : Edge b e i h a) (q : Edge b e h j r) :
    C (a ⊔ r) (b.x i ⊔ b.x j) ≤ b.D + 3*e := by
  have l : C a (b.x h ⊔ (b.x i ⊔ b.x j)) ≤ e := p.cost (by incl) (by incl)
  have w : C r (b.x h ⊔ (b.x i ⊔ b.x j)) ≤ e := q.cost (by incl) (by incl)
  linarith only [c_via (a ⊔ r) (b.x h) (b.x i ⊔ b.x j), c_collect l w,
    che (b.x h) (b.x i ⊔ b.x j),m.high h]

theorem low₂ (m : Base b e) (p : Edge b e i h a) (q : Edge b e h j r) (ij : i ≠ j) :
    2*b.D - 7*e ≤ H (a ⊔ r) := by
  linarith only [p.adjoinH m (q.outside p.diff.symm ij.symm) (q.low m)]

/-- A new path through k contributes at least D-O(e), even conditional on
    both endpoints and another path through h. -/
theorem path_low (m : Base b e)
    (a₀ : Edge b e i h a) (b₀ : Edge b e h j r)
    (a₁ : Edge b e i k u) (b₁ : Edge b e k j s) (hk : h ≠ k) :
    b.D - 5*e ≤ C (u ⊔ s) ((b.x i ⊔ b.x j) ⊔ (a ⊔ r)) := by
  have l := c_collect (b.stash a₁.diff b₁.diff.symm)
    (c_collect (a₀.outside a₁.diff hk) (b₀.outside hk b₁.diff.symm))
  have lo := a₁.rev.reveal m l
  exact le_trans (by linarith only [lo] :
    b.D - 5*e ≤ C u ((b.x i ⊔ b.x j) ⊔ (a ⊔ r))) (c_mono le_sup_left)

theorem path_high (m : Base b e)
    (unit : Good b e b.E) (p : Good b e A) (q : Good b e B)
    (ih : i ≠ h) (hj : h ≠ j) (ik : i ≠ k) (kj : k ≠ j) (hk : h ≠ k) :
    C (A i k ⊔ B k j) (A i h ⊔ B h j) ≤ b.D + 5*e := by
  have t := p.after ih ik hk
  have t' := q.before hk.symm kj hj
  rw [b.sym k h] at t'
  have le₁ : C (A i k) (b.E h k ⊔ (A i h ⊔ B h j)) ≤ e := c_pad t (by incl)
  have le₂ : C (B k j) (b.E h k ⊔ (A i h ⊔ B h j)) ≤ e := c_pad t' (by incl)
  linarith only [c_via (A i k ⊔ B k j) (b.E h k) (A i h ⊔ B h j), c_collect le₁ le₂,
    che (b.E h k) (A i h ⊔ B h j), (unit.edge hk).high m]

end Bag
