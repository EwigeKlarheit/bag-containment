import Bag.EffectiveGrid

namespace Bag.Effective.Mesh.Grid
open scoped Classical
noncomputable section
variable {I W D : Type} (b : Plan I W) (π : W → Finset I)

abbrev X (π : W → Finset I) (D : Type) :=
  Bool ⊕ (I → D) ⊕ (Σ w : W, (↥(π w) → D))

def enc (r : I → D) : X π D := .inr (.inl r)
def cell (w : W) (v : ↥(π w) → D) : X π D := .inr (.inr ⟨w,v⟩)
def atCell (r : I → D) (w : W) : X π D := cell π w (Form.restrict (π w) r)
def origin : X π D := .inl false
def remote : X π D := .inl true

theorem enc_inj : Function.Injective (enc (D:=D) π) :=
  fun _ _ eq => Sum.inl.inj (Sum.inr.inj eq)
theorem cell_inj (w : W) : Function.Injective (cell (D:=D) π w) :=
  fun _ _ eq => eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj eq))).2

structure Views : Prop where
  atom : ∀ i, π (b.atom i) = {i}
  base : π (b.node []) = ∅
  pos : ∀ l ∈ b.pos, π (b.node l) = l.toFinset
  neg : ∀ l ∈ b.neg, ∀ z, z <:+ l → π (b.node z) = z.toFinset

#print axioms cell_inj
end
end Bag.Effective.Mesh.Grid
