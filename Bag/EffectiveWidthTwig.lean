import Bag.EffectiveWidthJoin
namespace Bag.Raw.Width
open scoped Classical
open Finset
noncomputable section
variable {V W R S P I : Type} {a : R → Type} {b : S → Type}

def Twig (o : Open b P) (x y z : P) (k : ℕ) : Prop :=
  ∀ side : Bool, ∃ (J : Type) (_ : Finite J) (B : J → Finset (P ⊕ o.Y))
    (t : Tree (fun i v => v ∈ B i) k),
    (∀ i, (B i).card ≤ 3) ∧
    (∀ v, ∃ i, v ∈ B i) ∧
    (∀ u ∈ o.body, ∃ i, ∀ j, u.args j ∈ B i) ∧
    Sum.inl y ∈ B t.root ∧ Sum.inl (if side then z else x) ∈ B t.root ∧
    ∀ s : Bool, ∃ j, Sum.inl y ∈ B j ∧ Sum.inl (if s then z else x) ∈ B j

theorem Tree.image [DecidableEq W] {k : ℕ} {B : I → Finset V}
    (t : Tree (fun i v => v ∈ B i) k) (f : V → W) (inj : Function.Injective f) :
    ∃ u : Tree (fun i w => w ∈ (B i).image f) k, u.root = t.root := by
  refine ⟨⟨t.root,t.parent,t.depth,t.bound,t.down,?_⟩,rfl⟩
  intro i j w e a b
  obtain ⟨v,hv,rfl⟩ := mem_image.mp a
  obtain ⟨p,hp,eq⟩ := mem_image.mp b
  obtain rfl := inj eq
  exact (t.meet i j _ e hv hp).imp (fun m => ⟨m.1,mem_image_of_mem f m.2⟩)
    (fun m => ⟨m.1,mem_image_of_mem f m.2⟩)

theorem twig_expand (G : Gadget.Family a b) (q : CQ a) (x y z : ∀ r, a r)
    (k c : ℕ) (h : Join q.body x y z k) (safe : q.Safe)
    (hp : ∀ r, Twig (G r) (x r) (y r) (z r) c) :
    TreeWidth (Gadget.expand G q).body 2 := by
  let l := q.body
  obtain ⟨t,s,d,fit⟩ := fit_exists h
  choose J fin B u loc using fun i : Fin l.length => hp (l.get i).sym (s i)
  let D := fun p : Σ i, J i => (B p.1 p.2).image (pin G l p.1)
  let A := fun i (j : J i) (v : q.V ⊕ Hidden G l) => v ∈ D ⟨i,j⟩
  letI : ∀ i, Finite (J i) := fin
  choose trees rt using fun i => (u i).image (pin G l i) (pin_inj G l h.2.1 i)
  refine ⟨Σ i, J i,inferInstance,D,k*(c+1)+c,?_,?_,?_,?_⟩
  · apply expansion_tree G l x y z fit A trees
    · intro i r w hw
      obtain ⟨p,_,eq⟩ := mem_image.mp hw
      exact ⟨p,eq⟩
    · intro i v hv
      rw [rt i]
      rcases hv with rfl|rfl
      · exact mem_image_of_mem (pin G l i) (loc i).2.2.2.1
      · exact mem_image_of_mem (pin G l i) (loc i).2.2.2.2.1
    · intro i e
      obtain ⟨j,hy,ho⟩ := (loc i).2.2.2.2.2 e
      refine ⟨j,?_⟩
      rintro v (rfl|rfl)
      · exact mem_image_of_mem (pin G l i) hy
      · exact mem_image_of_mem (pin G l i) ho
  · rintro ⟨i,r⟩
    exact (card_image_le (f:=pin G l i) (s:=B i r)).trans ((loc i).1 r)
  · rintro (v|v)
    · obtain ⟨a,ha,j,rfl⟩ := safe v
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
      obtain ⟨r,hr⟩ := (loc i).2.1 (.inl j)
      exact ⟨⟨i,r⟩,mem_image_of_mem (pin G l i) hr⟩
    · obtain ⟨i,j,rfl⟩ := point_all (frag G) l v
      obtain ⟨r,hr⟩ := (loc i).2.1 (.inr j)
      exact ⟨⟨i,r⟩,mem_image_of_mem (pin G l i) hr⟩
  · intro e he
    obtain ⟨i,v,hv,rfl⟩ := (mem_each (frag G) l e).mp he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    rw [← pin_eq G l i p]
    obtain ⟨r,hr⟩ := (loc i).2.2.1 p hp
    exact ⟨⟨i,r⟩,fun j => mem_image_of_mem (pin G l i) (hr j)⟩

#print axioms twig_expand
end
end Bag.Raw.Width
