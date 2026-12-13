import Bag.EffectiveWidthTree
namespace Bag.Raw.Width
open scoped Classical
noncomputable section

variable {I V W : Type} {J : I → Type} {B : I → V → Prop} {k c : ℕ}
  {A : ∀ i, J i → W → Prop}

/-- Substitute a rooted tree for each old node. Each replaced edge joins
    the new child root to one chosen interface bag of the parent piece. -/
theorem tree_bind (t : Tree B k) (u : ∀ i, Tree (A i) c)
    (socket : ∀ i, J (t.parent i))
    (cross : ∀ i j r s w, i ≠ j → A i r w → A j s w →
      (i ≠ t.root ∧ A i (u i).root w ∧ A (t.parent i) (socket i) w) ∨
      (j ≠ t.root ∧ A j (u j).root w ∧ A (t.parent j) (socket j) w)) :
    Nonempty (Tree (fun x : Σ i, J i => A x.1 x.2) (k * (c+1) + c)) := by
  let up : (Σ i, J i) → (Σ i, J i) := fun x =>
    if x.2 = (u x.1).root then ⟨t.parent x.1,socket x.1⟩
    else ⟨x.1,(u x.1).parent x.2⟩
  let rt : Σ i, J i := ⟨t.root,(u t.root).root⟩
  let D : (Σ i, J i) → ℕ := fun x => t.depth x.1 * (c+1) + (u x.1).depth x.2
  have local_up (i) (r : J i) (e : r ≠ (u i).root) :
      (⟨i,r⟩ : Σ i, J i) ≠ rt ∧ up ⟨i,r⟩ = ⟨i,(u i).parent r⟩ := by
    constructor
    · intro h
      obtain ⟨hi,hr⟩ := Sigma.mk.inj h
      subst i
      exact e (eq_of_heq hr)
    · exact if_neg e
  have cross_up (i) (r : J i) (w : W) (h : A i r w)
      (m : i ≠ t.root ∧ A i (u i).root w ∧ A (t.parent i) (socket i) w) :
      (⟨i,r⟩ : Σ i, J i) ≠ rt ∧ A (up ⟨i,r⟩).1 (up ⟨i,r⟩).2 w := by
    by_cases e : r = (u i).root
    · refine ⟨fun he => m.1 (Sigma.mk.inj he).1,?_⟩
      have he : up ⟨i,r⟩ = ⟨t.parent i,socket i⟩ := if_pos e
      rw [he]
      exact m.2.2
    · obtain ⟨ne,eq⟩ := local_up i r e
      refine ⟨ne,?_⟩
      rw [eq]
      exact ((u i).meet r _ w e h m.2.1).resolve_right (fun z => z.1 rfl) |>.2
  refine ⟨⟨rt,up,D,fun x =>
    Nat.add_le_add (Nat.mul_le_mul_right _ (t.bound _)) ((u x.1).bound _),?_,?_⟩⟩
  · rintro ⟨i,r⟩ nr
    by_cases e : r = (u i).root
    · have hi : i ≠ t.root := by
        intro he
        subst i
        exact nr (congrArg (Sigma.mk t.root) e)
      have h := Nat.mul_le_mul_right (c+1) (show t.depth (t.parent i)+1 ≤ t.depth i from t.down _ hi)
      rw [Nat.add_mul,one_mul] at h
      have g := (u (t.parent i)).bound (socket i)
      simp only [D,up,if_pos e]
      omega
    · rw [(local_up i r e).2]
      exact Nat.add_lt_add_left ((u i).down _ e) _
  · rintro ⟨i,r⟩ ⟨j,s⟩ w h hr hs
    by_cases e : i = j
    · subst j
      have rs : r ≠ s := fun eq => h (congrArg (Sigma.mk i) eq)
      rcases (u i).meet r s w rs hr hs with ⟨nr,pr⟩|⟨ns,ps⟩
      · exact .inl ⟨(local_up i r nr).1, by rw [(local_up i r nr).2]; exact pr⟩
      · exact .inr ⟨(local_up i s ns).1, by rw [(local_up i s ns).2]; exact ps⟩
    · exact (cross i j r s w e hr hs).imp (cross_up i r w hr) (cross_up j s w hs)

#print axioms tree_bind
end
end Bag.Raw.Width
