import Bag.EffectiveWidthPath
import Bag.EffectiveJHom

namespace Bag.Effective.J
open Raw Corridor
noncomputable section
variable {A : Type}

/-- A finite path decomposition of an undirected simple graph. -/
def Graph.PathWidth (g : Graph A) (k : ℕ) : Prop :=
  ∃ (N : ℕ) (B : Fin (N+1) → Finset A),
    (∀ i, (B i).card ≤ k+1) ∧ (∀ v, ∃ i, v ∈ B i) ∧
    (∀ i j t, i ≤ j → j ≤ t → ∀ v, v ∈ B i → v ∈ B t → v ∈ B j) ∧
    ∀ x y, g.edge x y → ∃ i, x ∈ B i ∧ y ∈ B i

theorem path_frame (q : CQ binary) (h : Bright q) (k : ℕ) (w : Width.Path q.body k) :
    (frame q h).PathWidth k := by
  obtain ⟨N,B,bound,all,span,cover⟩ := Width.finite_path _ _ w
  refine ⟨N,B,bound,all,span,?_⟩
  rintro x y (⟨u,hu,rfl,rfl⟩|⟨u,hu,rfl,rfl⟩)
  · obtain ⟨i,hi⟩ := cover u hu
    exact ⟨i,hi false,hi true⟩
  · obtain ⟨i,hi⟩ := cover u hu
    exact ⟨i,hi true,hi false⟩

theorem path_decorate (q : CQ binary) (k : ℕ) (w : Width.Path q.body k) :
    Width.Path (decorate q).body (k+7) := by
  apply Width.path_expand indicator q k 7 w
  intro r
  change Fintype.card Inside ≤ 7
  decide +kernel

theorem path_bright (q : CQ binary) {g : ℕ} (h : Shape g q) (k : ℕ) (w : Width.Path q.body k) :
    (frame (decorate q) (bright q h)).PathWidth (k+7) :=
  path_frame _ _ _ (path_decorate q k w)

#print axioms path_frame
#print axioms path_decorate
#print axioms path_bright
end
end Bag.Effective.J
