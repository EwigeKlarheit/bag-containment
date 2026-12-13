import Bag.EffectiveWidthBind
import Bag.EffectiveWidthEach
namespace Bag.Raw.Width
open scoped Classical
noncomputable section
variable {V W R S : Type} {a : R → Type} {b : S → Type}

theorem occ_rename {u : Atom b V} {w : W} {f : V → W} :
    occ (u.rename f) w ↔ ∃ v, occ u v ∧ f v = w := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,rfl⟩
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩

theorem occ_map {u : Atom b V} {v : V} {f : V → W} (h : occ u v) :
    occ (u.rename f) (f v) := occ_rename.mpr ⟨v,h,rfl⟩

theorem Tree.map {I : Type} {k : ℕ} {C : I → V → Prop} (t : Tree C k) (f : V → W)
    (inj : Function.Injective f) (D : I → W → Prop)
    (h : ∀ i w, D i w ↔ ∃ v, C i v ∧ f v = w) : Nonempty (Tree D k) := by
  refine ⟨⟨t.root,t.parent,t.depth,t.bound,t.down,?_⟩⟩
  intro i j w e a b
  obtain ⟨v,hv,rfl⟩ := (h _ _).mp a
  obtain ⟨u,hu,eq⟩ := (h _ _).mp b
  obtain rfl := inj eq
  exact (t.meet i j _ e hv hu).imp
    (fun m => ⟨m.1,(h _ _).mpr ⟨_,m.2,rfl⟩⟩)
    (fun m => ⟨m.1,(h _ _).mpr ⟨_,m.2,rfl⟩⟩)

theorem Tree.rename {I : Type} {k : ℕ} {F : I → Atom b V}
    (t : Tree (fun i => occ (F i)) k) (f : V → W) (inj : Function.Injective f) :
    ∃ u : Tree (fun i => occ ((F i).rename f)) k, u.root = t.root := by
  refine ⟨⟨t.root,t.parent,t.depth,t.bound,t.down,?_⟩,rfl⟩
  intro i j w e a b
  obtain ⟨v,hv,rfl⟩ := occ_rename.mp a
  obtain ⟨p,hp,eq⟩ := occ_rename.mp b
  obtain rfl := inj eq
  exact (t.meet i j _ e hv hp).imp (fun m => ⟨m.1,occ_map m.2⟩) (fun m => ⟨m.1,occ_map m.2⟩)

variable (G : Gadget.Family a b) (l : Body a V)

abbrev frag (u : Atom a V) := Gadget.wire (G u.sym) u.args

abbrev Hidden := (Open.each (frag G) l).Y

def pin (i : Fin l.length) : a (l.get i).sym ⊕ (G (l.get i).sym).Y → V ⊕ Hidden G l :=
  Sum.map (l.get i).args (point (frag G) l i)

theorem pin_inj (reg : ∀ u ∈ l, Function.Injective u.args) (i : Fin l.length) :
    Function.Injective (pin G l i) :=
  (reg _ (l.get_mem i)).sumMap (point_inj _ _ _)

theorem pin_eq (i : Fin l.length) (v : Atom b (a (l.get i).sym ⊕ (G (l.get i).sym).Y)) :
    v.rename (pin G l i) =
    (v.rename (Sum.map (l.get i).args id)).rename (put (frag G) l i) := by
  have h : pin G l i = put (frag G) l i ∘ Sum.map (l.get i).args id := by
    funext z; cases z <;> rfl
  rw [h]
  rfl

theorem pin_public {i j : Fin l.length} (e : i ≠ j) {w : V ⊕ Hidden G l}
    (p : a (l.get i).sym ⊕ (G (l.get i).sym).Y)
    (q : a (l.get j).sym ⊕ (G (l.get j).sym).Y)
    (h : pin G l i p = w) (g : pin G l j q = w) :
    ∃ v, w = Sum.inl v ∧ occ (l.get i) v ∧ occ (l.get j) v := by
  subst w
  rcases p with r|r <;> rcases q with s|s
  · exact ⟨_,rfl,⟨r,rfl⟩,⟨s,Sum.inl.inj g⟩⟩
  · cases g
  · cases g
  · exact False.elim (e (point_separate _ _ _ _ (Sum.inr.inj g.symm)))

theorem lifted_mem {J : Fin l.length → Type}
    (F : ∀ i, J i → Atom b (a (l.get i).sym ⊕ (G (l.get i).sym).Y))
    (hF : ∀ i u, u ∈ (G (l.get i).sym).body ↔ ∃ j, F i j = u)
    (u : Atom b (V ⊕ Hidden G l)) :
    u ∈ (Open.each (frag G) l).body ↔
    ∃ z : Σ i, J i, (F z.1 z.2).rename (pin G l z.1) = u := by
  constructor
  · intro h
    obtain ⟨i,v,hv,rfl⟩ := (mem_each _ _ _).mp h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    obtain ⟨j,rfl⟩ := (hF i p).mp hp
    exact ⟨⟨i,j⟩,pin_eq _ _ _ _⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact (mem_each _ _ _).mpr ⟨i,_,
      List.mem_map_of_mem ((hF i _).mpr ⟨j,rfl⟩),(pin_eq _ _ i _).symm⟩

theorem lifted_inj (reg : ∀ u ∈ l, Function.Injective u.args)
    (nd : (Open.each (frag G) l).body.Nodup) {J : Fin l.length → Type}
    (F : ∀ i, J i → Atom b (a (l.get i).sym ⊕ (G (l.get i).sym).Y))
    (hF : ∀ i u, u ∈ (G (l.get i).sym).body ↔ ∃ j, F i j = u)
    (inj : ∀ i, Function.Injective (F i)) :
    Function.Injective (fun z : Σ i, J i => (F z.1 z.2).rename (pin G l z.1)) := by
  rintro ⟨i,r⟩ ⟨j,s⟩ e
  have ij := put_unique (frag G) l nd i j _ _
    (List.mem_map_of_mem ((hF i _).mpr ⟨r,rfl⟩))
    (List.mem_map_of_mem ((hF j _).mpr ⟨s,rfl⟩))
    ((pin_eq G l i _).symm.trans (e.trans (pin_eq G l j _)))
  subst j
  exact congrArg (Sigma.mk i) (inj i (rename_inj (pin_inj G l reg i) e))

#print axioms lifted_mem
#print axioms lifted_inj
end
end Bag.Raw.Width
