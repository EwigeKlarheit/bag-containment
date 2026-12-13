import Bag.EffectiveWidthLift
namespace Bag.Raw.Width
open scoped Classical
noncomputable section
variable {V R S : Type} {a : R → Type} {b : S → Type}

def Fit (l : Body a V) (x y z : ∀ r, a r) {k : ℕ}
    (t : Tree (fun i => occ (l.get i)) k) (s d : Fin l.length → Bool) : Prop :=
  ∀ i, i ≠ t.root → ∀ v, occ (l.get i) v → occ (l.get (t.parent i)) v →
    pair x y z (l.get i) (s i) v ∧ pair x y z (l.get (t.parent i)) (d i) v

theorem fit_exists {l : Body a V} {x y z : ∀ r, a r} {k : ℕ} (h : Join l x y z k) :
    ∃ (t : Tree (fun i => occ (l.get i)) k) (s d : Fin l.length → Bool), Fit l x y z t s d := by
  obtain ⟨t,ht⟩ := h.2.2
  have aux (i : Fin l.length) : ∃ s d : Bool, i ≠ t.root → ∀ v, occ (l.get i) v →
      occ (l.get (t.parent i)) v → pair x y z (l.get i) s v ∧
        pair x y z (l.get (t.parent i)) d v := by
    by_cases e : i = t.root
    · exact ⟨false,false,fun hn => False.elim (hn e)⟩
    obtain ⟨s,d,pr⟩ := ht i e
    exact ⟨s,d,fun _ => pr⟩
  choose s d hd using aux
  exact ⟨t,s,d,hd⟩

theorem expansion_tree (G : Gadget.Family a b) (l : Body a V) (x y z : ∀ r, a r)
    {k c : ℕ} {t : Tree (fun i => occ (l.get i)) k} {s d : Fin l.length → Bool}
    (fit : Fit l x y z t s d)
    {J : Fin l.length → Type} (A : ∀ i, J i → V ⊕ Hidden G l → Prop)
    (u : ∀ i, Tree (A i) c)
    (ran : ∀ i r w, A i r w → ∃ p, pin G l i p = w)
    (root : ∀ i v, pair x y z (l.get i) (s i) v → A i (u i).root (.inl v))
    (ports : ∀ i e, ∃ j, ∀ v, pair x y z (l.get i) e v → A i j (.inl v)) :
    Nonempty (Tree (fun j : Σ i, J i => A j.1 j.2) (k*(c+1)+c)) := by
  choose conn hc using ports
  apply tree_bind t u (fun i => conn (t.parent i) (d i))
  intro i j r p w e hr hp
  obtain ⟨r',ar⟩ := ran _ _ _ hr
  obtain ⟨p',ap⟩ := ran _ _ _ hp
  obtain ⟨v,rfl,hi,hj⟩ := pin_public G l e _ _ ar ap
  have up (m) (hm : occ (l.get m) v)
      (h : m ≠ t.root ∧ occ (l.get (t.parent m)) v) :
      m ≠ t.root ∧ A m (u m).root (.inl v) ∧
      A (t.parent m) (conn (t.parent m) (d m)) (.inl v) := by
    obtain ⟨left,right⟩ := fit m h.1 v hm h.2
    exact ⟨h.1,root _ _ left,hc _ _ _ right⟩
  exact (t.meet i j _ e hi hj).imp (up i hi) (up j hj)

theorem join_expand (G : Gadget.Family a b) (q : CQ a) (x y z : ∀ r, a r)
    (k c : ℕ) (h : Join q.body x y z k)
    (hp : ∀ r, Piece (G r) (x r) (y r) (z r) c)
    (hn : (Gadget.expand G q).body.Nodup) :
    Acyclic (Gadget.expand G q).body (k*(c+1)+c) := by
  let l := q.body
  obtain ⟨t,s,d,fit⟩ := fit_exists h
  choose J fin F u loc using fun i : Fin l.length => hp (l.get i).sym (s i)
  let Q := fun p : Σ i, J i => (F p.1 p.2).rename (pin G l p.1)
  let A := fun i (j : J i) => occ (Q ⟨i,j⟩)
  have mem := fun i => (loc i).1
  letI : ∀ i, Finite (J i) := fin
  refine ⟨hn,Σ i, J i,inferInstance,Q,lifted_mem G l F mem,
    lifted_inj G l h.2.1 hn F mem (fun i => (loc i).2.1),?_⟩
  choose trees rt using fun i => (u i).rename (pin G l i) (pin_inj G l h.2.1 i)
  apply expansion_tree G l x y z fit A trees
  · intro i r w hw
    obtain ⟨p,_,eq⟩ := occ_rename.mp hw
    exact ⟨p,eq⟩
  · intro i v hv
    rw [rt i]
    rcases hv with rfl|rfl
    · exact occ_map (f:=pin G l i) (loc i).2.2.1
    · exact occ_map (f:=pin G l i) (loc i).2.2.2.1
  · intro i e
    obtain ⟨j,hy,ho⟩ := (loc i).2.2.2.2 e
    refine ⟨j,?_⟩
    rintro v (rfl|rfl)
    · exact occ_map (f:=pin G l i) hy
    · exact occ_map (f:=pin G l i) ho

#print axioms expansion_tree
#print axioms join_expand
end
end Bag.Raw.Width
