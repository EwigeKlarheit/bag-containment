import Bag.Uniform
import Bag.Rank
import Mathlib.LinearAlgebra.Dual.Lemmas

/- A single uniformly sampled linear form realizes the entire subspace
   lattice. Restrictions identify joins and every marginal is flat. -/
namespace Bag.Rank
open Finset Module Real Sample
open scoped Classical
noncomputable section

variable (K V : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Values on a basis specify a linear form uniquely. -/
def formEquiv : (Fin (finrank K V) → K) ≃ Dual K V :=
  ((finBasis K V).constr K).toEquiv

local instance formFinite : Fintype (Dual K V) :=
  Fintype.ofEquiv _ (formEquiv K V)

theorem card_forms : Fintype.card (Dual K V) = Fintype.card K ^ finrank K V := by
  rw [← Fintype.card_congr (formEquiv K V),Fintype.card_fun,Fintype.card_fin]

abbrev source : Sample := uniform (Dual K V)

theorem log_pos_card : 0 < log (Fintype.card K : ℝ) :=
  log_pos (by exact_mod_cast (Fintype.one_lt_card (α := K)))

variable {K V}

def realize (a : Submodule K V) : (source K V).Var :=
  (source K V).obs a.subtype.dualMap

theorem realize_same (a : Submodule K V) (f g : Dual K V) :
    (realize a).same f g ↔ ∀ v ∈ a, f v = g v := by
  rw [realize,observed]
  constructor
  · intro h v hv
    exact DFunLike.congr_fun h (⟨v,hv⟩ : a)
  · intro h
    exact LinearMap.ext (fun v => h v v.property)

theorem realize_bot : realize (⊥ : Submodule K V) = ⊥ := by
  apply bot_unique
  apply Var.le
  intro f g _
  rw [realize_same]
  intro v hv
  rw [(Submodule.mem_bot K).mp hv,map_zero,map_zero]

theorem realize_sup (a b : Submodule K V) : realize (a ⊔ b) = realize a ⊔ realize b := by
  apply le_antisymm <;> apply Var.le <;> intro f g h
  · rw [Var.joint,realize_same,realize_same] at h
    rw [realize_same]
    intro v hv
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add,map_add,h.1 x hx,h.2 y hy]
  · rw [realize_same] at h
    rw [Var.joint,realize_same,realize_same]
    exact ⟨fun v hv => h v (Submodule.mem_sup_left hv),
      fun v hv => h v (Submodule.mem_sup_right hv)⟩

theorem realize_join {ι : Type*} (t : Finset ι) (v : ι → Submodule K V) :
    t.sup (fun i => realize (v i)) = realize (t.sup v) := by
  induction t using Finset.induction with
  | empty => rw [sup_empty,sup_empty,realize_bot]
  | insert i t _ ih => rw [sup_insert,sup_insert,ih,realize_sup]

theorem realize_flat (a : Submodule K V) : (realize a).Flat :=
  flat_hom (f := a.subtype.dualMap) (map_add _)

theorem realize_mass (a : Submodule K V) (w : (source K V).Ω) :
    (realize a).mass w = ((Fintype.card K : ℝ) ^ finrank K a)⁻¹ := by
  have onto : Function.Surjective a.subtype.dualMap :=
    LinearMap.dualMap_surjective_iff.mpr a.subtype_injective
  rw [realize,Var.mass_of_flat onto (realize_flat a),card_forms,Nat.cast_pow]

theorem realize_height (a : Submodule K V) :
    H (realize a) = log (Fintype.card K : ℝ) * H a := by
  rw [Var.height,h_rank]
  simp only [realize_mass,log_inv,neg_neg,mean_const,log_pow,mul_comm]

/-- Exact probabilities of all atoms in every joint support, including
    repeated observations and the empty join. -/
theorem joint_mass {ι : Type*} (t : Finset ι) (v : ι → Submodule K V)
    (w : (source K V).Ω) :
    (t.sup (fun i => realize (v i))).mass w =
      ((Fintype.card K : ℝ) ^ finrank K ↥(t.sup v : Submodule K V))⁻¹ := by
  rw [realize_join,realize_mass]

#print axioms realize_sup
#print axioms realize_height
#print axioms joint_mass
end
end Bag.Rank
