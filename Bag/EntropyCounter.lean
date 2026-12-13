import Bag.Realize
import Bag.Morphism
import Mathlib.Algebra.Field.IsField
import Mathlib.Data.ZMod.Basic

/- Passage from finite-rank countermodels to strictly positive finite
   probability spaces, with no approximation or asymptotic limit. -/
namespace Bag
open Finset Real
noncomputable section

variable {σ : Type*} [Fintype σ] (prog : σ → Ins σ) (s : σ)

namespace Rank
variable (K : Type) [Field K] [Fintype K]

theorem realized_profile (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    Profile (realize (K := K) (V := V)) (log (Fintype.card K : ℝ)) :=
  Profile.of_sup realize_sup realize_height

/-- Over any fixed finite field, every halting run violates the entropy
    inequality for every nonnegative coefficient, with linear observations. -/
theorem flat_counterexample (h : Stops prog s) (N : ℝ) (nonneg : 0 ≤ N) :
    ∃ (Ω : Type) (_ : Fintype Ω) (v : Values (St σ) (Space K Ω)),
      ¬ Law prog s (v.map realize) N := by
  obtain ⟨n,run,stop⟩ := finished prog s h
  obtain ⟨Ω,inst,v,gap⟩ := halts (machine prog s) K n run stop N nonneg
  refine ⟨Ω,inst,v,?_⟩
  rw [(realized_profile K _).law_iff (log_pos_card K)]
  exact not_le_of_gt gap

end Rank

/-- A binary source suffices. Every joint cell has a probability which is
    exactly a reciprocal power of two. The exponent can depend on the joint
    observation but is independent of the point in the sample space. -/
theorem entropy_counter_uniform (h : Stops prog s) (N : ℝ) (nonneg : 0 ≤ N) :
    ∃ (d : Sample) (α : Type) (f : α → d.Var) (v : Values (St σ) α),
      (∃ m : ℕ, Fintype.card d.Ω = 2^m) ∧ (∀ i j, d.p i = d.p j) ∧
      (∀ t : Finset α, ∃ n : ℕ, ∀ i, (t.sup f).mass i = ((2 : ℝ)^n)⁻¹) ∧
      ¬ Law prog s (v.map f) N := by
  have binary : IsField (ZMod 2) := by
    refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
    exact (by decide : ∀ a : ZMod 2, a ≠ 0 → ∃ b, a*b = 1)
  letI : Field (ZMod 2) := binary.toField
  obtain ⟨Ω,inst,v,gap⟩ := Rank.flat_counterexample prog s (ZMod 2) h N nonneg
  let V := Ix → Ω → ZMod 2
  refine ⟨Rank.source (ZMod 2) V, Rank.Space (ZMod 2) Ω, Rank.realize, v,
    ⟨Module.finrank (ZMod 2) V,?_⟩,fun _ _ => rfl,?_,gap⟩
  · exact (Rank.card_forms (ZMod 2) V).trans (by rw [ZMod.card])
  · intro t
    refine ⟨Module.finrank (ZMod 2) ↥(t.sup id : Rank.Space (ZMod 2) Ω),fun i => ?_⟩
    simpa only [id_eq,ZMod.card,Nat.cast_ofNat] using Rank.joint_mass t id i

/-- Strict counterexample in the original finite-probability semantics. -/
theorem entropy_counter (h : Stops prog s) (N : ℝ) (nonneg : 0 ≤ N) :
    ∃ (d : Sample) (v : Values (St σ) d.Var), ¬ Law prog s v N := by
  obtain ⟨d,α,f,v,_,_,_,gap⟩ := entropy_counter_uniform prog s h N nonneg
  exact ⟨d,v.map f,gap⟩

#print axioms Rank.realized_profile
#print axioms Rank.flat_counterexample
#print axioms entropy_counter_uniform
#print axioms entropy_counter
end
end Bag
