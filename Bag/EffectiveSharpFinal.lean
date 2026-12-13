import Bag.EffectiveSharpTri
import Bag.EffectiveSharpSimple
import Bag.EffectiveHookFinal
import Bag.EffectiveCompleteness

/- Manuscript Theorems 23–25. The predicates use an explicit finite
   description of the query pair. All effective upper bounds ruled out
   here may depend on the entire pair, not merely its length. -/
namespace Bag.Effective.Sharp
open Raw Corridor Flat J
noncomputable section

variable {R : Type} {a : R → Type} [Fintype R] [∀ r, Fintype (a r)]

def NoSmall (s : Schema a) (C : Pair → Prop) :=
  ∀ f : Pair → ℕ, Computable f → ∃ w, C w ∧ (∀ u, ¬Included u w) ∧
    ∀ (sets : Bool) (t : Trial), count sets w.1 w.2.2 t < count sets w.1 w.2.1 t →
      let y := decoded s sets (Equiv.refl (Fin t.1)) t.2.2
      f w < t.1 ∧ f w < (Flat.support y).card ∧ f w < Flat.total y

theorem witness (s : Schema a) {C : ℕ → Pair → Prop} {k : ℕ}
    (z : Conclusion C Included (Cost s) k) : NoSmall s (Within C k) := by
  intro f hf
  obtain ⟨w,n,h,bad,gt,cost⟩ := z.unbounded _
    (Primrec.nat_mul.to_comp.comp (Primrec.const 3).to_comp hf)
  obtain ⟨heavy,large⟩ := cost_explicit s cost gt.le
  exact ⟨w,h,bad,fun v t e => ⟨heavy.2 v t e,large v t e⟩⟩

def NoSmallGraph (C : Pair → Prop) :=
  ∀ f : Pair → ℕ, Computable f → ∃ w, C w ∧ Demanding (f w) w

theorem graph_witness {k : ℕ} (z : Conclusion Simple (fun _ => Compared) Price k) :
    NoSmallGraph (Within Simple k) := by
  intro f hf
  obtain ⟨w,n,h,_,gt,fail,q,p,l,r,hw,cost⟩ := z.unbounded _
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Primrec.const 4).to_comp hf)
      (Primrec.const 2).to_comp)
  refine ⟨w,h,fail,q,p,l,r,hw,?_⟩
  intro D _ g e
  obtain ⟨v,b⟩ := cost D g e
  change 4 * f w + 2 < n at gt
  omega

theorem ternary_23_24 : ∃ K, Conclusion Tri Included (Cost ter) K ∧ NoSmall ter (Within Tri K) := by
  obtain ⟨K,t⟩ := ternary
  exact ⟨K,t,witness _ t⟩

theorem directed_23_24 (g : ℕ) : ∃ K, Conclusion (Arrow g) Included (Cost bin) K ∧
    NoSmall bin (Within (Arrow g) K) := by
  obtain ⟨K,t⟩ := directed g
  exact ⟨K,t,witness _ t⟩

theorem undirected_23_24 : ∃ K, Conclusion Simple (fun _ => Compared) Price K ∧
    NoSmallGraph (Within Simple K) := by
  obtain ⟨K,t⟩ := undirected
  exact ⟨K,t,graph_witness t⟩

theorem promise_25 :
    (∀ p : Pair → Prop, (∀ w, Promised w → (p w ↔ Included false w)) →
      ¬REPred p ∧ ¬ComputablePred p) ∧
    ∀ f : Pair → ℕ, Computable f → ∃ w, Promised w ∧ Costly (f w) w :=
  ⟨fun p h => ⟨iron_nonRE p h,iron_undecidable p h⟩,no_binary_multiplicity_bound⟩

#print axioms ternary_23_24
#print axioms directed_23_24
#print axioms undirected_23_24
#print axioms promise_25
#print axioms Flat.complete
end
end Bag.Effective.Sharp
