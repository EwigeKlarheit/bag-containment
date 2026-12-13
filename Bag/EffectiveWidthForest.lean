import Bag.EffectiveWidthTree

/- Forest calculus for a designated placeholder at the root. The
   bijections preserve occurrence identity even for duplicate atoms. -/
namespace Bag.Raw.Width
noncomputable section
variable {V W R I J : Type} {a : R → Type} {u v : Atom a V}
  {l m : Body a V} {f : I → Atom a V} {g : J → Atom a V}
  {x y z : ∀ r, a r} {k d : ℕ}

def Index (l : Body a V) (f : I → Atom a V) : Prop :=
  ∃ e : I ≃ Fin l.length, ∀ i, l.get (e i) = f i

theorem Index.mem (h : Index l f) (i : I) : f i ∈ l := by
  obtain ⟨e,he⟩ := h
  exact List.mem_iff_get.mpr ⟨_,he i⟩

theorem Index.append (h : Index l f) (p : Index m g) :
    Index (l++m) (Sum.elim f g) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨r,hr⟩ := p
  refine ⟨((e.sumCongr r).trans finSumFinEquiv).trans
    (finCongr (List.length_append (as:=l) (bs:=m)).symm),?_⟩
  rintro (i|j)
  · change (l++m)[(e i).val] = f i
    rw [List.getElem_append_left (e i).isLt]
    exact he i
  · change (l++m)[l.length + (r j).val] = g j
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simpa using hr j

def above (u : Atom a V) (f : I → Atom a V) : Option I → Atom a V
  | none => u
  | some i => f i

theorem Index.cons (h : Index l f) (u : Atom a V) :
    Index (u::l) (above u f) := by
  obtain ⟨e,he⟩ := h
  refine ⟨(Equiv.optionCongr e).trans (finSuccEquiv _).symm,?_⟩
  rintro (_|i)
  · rfl
  · exact he i

theorem Index.rename (h : Index l f) (r : V → W) :
    Index (l.map (Atom.rename r)) (fun i => (f i).rename r) := by
  obtain ⟨e,he⟩ := h
  refine ⟨e.trans (finCongr (List.length_map (f:=Atom.rename r) (as:=l)).symm),?_⟩
  intro i
  rw [List.get_eq_getElem,List.getElem_map]
  exact congrArg (Atom.rename r) (he i)

def level (D : I → ℕ) : Option I → ℕ
  | none => 0
  | some i => D i + 1

def Link (x y z : ∀ r, a r) (u v : Atom a V) :=
  ∃ s d : Bool, ∀ w, occ u w → occ v w → pair x y z u s w ∧ pair x y z v d w

structure Stem (x y z : ∀ r, a r) (u : Atom a V) (f : I → Atom a V) (k : ℕ) where
  up : I → Option I
  rank : I → ℕ
  bound : ∀ i, rank i < k
  down : ∀ i, level rank (up i) ≤ rank i
  link : ∀ i, Link x y z (above u f (up i)) (f i)
  hit : ∀ i w, occ u w → occ (f i) w → occ (above u f (up i)) w
  meet : ∀ i j w, i ≠ j → occ (f i) w → occ (f j) w →
    occ (above u f (up i)) w ∨ occ (above u f (up j)) w

def Forest (x y z : ∀ r, a r) (u : Atom a V) (l : Body a V) (k : ℕ) : Prop :=
  ∃ (I : Type) (f : I → Atom a V), Index l f ∧ Nonempty (Stem x y z u f k)

namespace Forest

theorem nil : Forest x y z u [] k :=
  ⟨Empty,Empty.elim,⟨(Fintype.equivFinOfCardEq (by simp)),fun i => Empty.elim i⟩,
    ⟨⟨Empty.elim,Empty.elim,fun i => Empty.elim i,fun i => Empty.elim i,
      fun i => Empty.elim i,fun i => Empty.elim i,fun i => Empty.elim i⟩⟩⟩

theorem mono (h : Forest x y z u l k) (le : k ≤ d) : Forest x y z u l d := by
  obtain ⟨I,f,hf,⟨s⟩⟩ := h
  exact ⟨I,f,hf,⟨{s with bound := fun i => lt_of_lt_of_le (s.bound i) le}⟩⟩

theorem unary (cover : ∀ r i, i = x r ∨ i = y r ∨ i = z r)
    (one : ∀ a b, occ u a → occ v a → occ u b → occ v b → a = b) :
    Link x y z u v := by
  have exists_side (p : Atom a V) (w : V) (h : occ p w) : ∃ s, pair x y z p s w := by
    obtain ⟨i,rfl⟩ := h
    rcases cover _ i with rfl|rfl|rfl
    · exact ⟨false,.inr rfl⟩
    · exact ⟨false,.inl rfl⟩
    · exact ⟨true,.inr rfl⟩
  by_cases e : ∃ w, occ u w ∧ occ v w
  · obtain ⟨w,a,b⟩ := e
    obtain ⟨s,hs⟩ := exists_side u w a
    obtain ⟨d,hd⟩ := exists_side v w b
    exact ⟨s,d,fun t p q => one w t a b p q ▸ And.intro hs hd⟩
  · exact ⟨false,false,fun w p q => False.elim (e ⟨w,p,q⟩)⟩


theorem rename (h : Forest x y z u l k) {r : V → W} (inj : Function.Injective r) :
    Forest x y z (u.rename r) (l.map (Atom.rename r)) k := by
  obtain ⟨I,f,hf,⟨s⟩⟩ := h
  have eq (i : Option I) :
      above (u.rename r) (fun j => (f j).rename r) i = (above u f i).rename r := by
    cases i <;> rfl
  refine ⟨I,_,hf.rename r,⟨⟨s.up,s.rank,s.bound,s.down,?_,?_,?_⟩⟩⟩
  · intro i
    rw [eq]
    obtain ⟨a,b,p⟩ := s.link i
    refine ⟨a,b,?_⟩
    rintro _ ⟨m,rfl⟩ ⟨n,e⟩
    have hm := inj e
    obtain ⟨ha,hb⟩ := p _ ⟨m,rfl⟩ ⟨n,hm⟩
    exact ⟨ha.imp (congrArg r) (congrArg r),hb.imp (congrArg r) (congrArg r)⟩
  · rintro i _ ⟨m,rfl⟩ ⟨n,e⟩
    rw [eq]
    obtain ⟨j,hj⟩ := s.hit i _ ⟨m,rfl⟩ ⟨n,inj e⟩
    exact ⟨j,congrArg r hj⟩
  · rintro i j _ ne ⟨m,rfl⟩ ⟨n,e⟩
    rw [eq,eq]
    rcases s.meet i j _ ne ⟨m,rfl⟩ ⟨n,inj e⟩ with ⟨a,ha⟩|⟨a,ha⟩
    · exact .inl ⟨a,congrArg r ha⟩
    · exact .inr ⟨a,congrArg r ha⟩

theorem cons (h : Forest x y z v l k)
    (over : ∀ w, Body.Uses l w → occ u w → occ v w)
    (pairs : Link x y z u v) : Forest x y z u (v::l) (k+1) := by
  obtain ⟨I,f,hf,⟨s⟩⟩ := h
  let up : Option I → Option (Option I) := fun i => Option.map s.up i
  have cov (i : I) (w : V) (hw : occ (f i) w) (hu : occ u w) :=
    over w ⟨_,hf.mem i,hw⟩ hu
  refine ⟨_,_,hf.cons v,⟨⟨up,level s.rank,?_,?_,?_,?_,?_⟩⟩⟩
  · rintro (_|i)
    · exact Nat.zero_lt_succ _
    · exact Nat.succ_lt_succ (s.bound i)
  · rintro (_|i)
    · exact Nat.le_refl _
    · exact Nat.succ_le_succ (s.down i)
  · rintro (_|i)
    · exact pairs
    · exact s.link i
  · rintro (_|i) w hu hw
    · exact hu
    · exact s.hit i w (cov i w hw hu) hw
  · rintro (_|i) (_|j) w ne hi hj
    · exact False.elim (ne rfl)
    · exact .inr (s.hit j w hi hj)
    · exact .inl (s.hit i w hj hi)
    · exact s.meet i j w (fun e => ne (congrArg some e)) hi hj

theorem append (h : Forest x y z u l k) (g : Forest x y z u m k)
    (over : ∀ w, Body.Uses l w → Body.Uses m w → occ u w) :
    Forest x y z u (l++m) k := by
  obtain ⟨I,f,hf,⟨s⟩⟩ := h
  obtain ⟨J,g,hg,⟨t⟩⟩ := g
  let up : I ⊕ J → Option (I ⊕ J) :=
    Sum.elim (fun i => (s.up i).map Sum.inl) (fun j => (t.up j).map Sum.inr)
  let rank : I ⊕ J → ℕ := Sum.elim s.rank t.rank
  have sl (i : I) : above u (Sum.elim f g) (up (.inl i)) = above u f (s.up i) := by
    change above _ _ (Option.map _ (s.up i)) = _
    cases s.up i <;> rfl
  have sr (j : J) : above u (Sum.elim f g) (up (.inr j)) = above u g (t.up j) := by
    change above _ _ (Option.map _ (t.up j)) = _
    cases t.up j <;> rfl
  refine ⟨_,_,hf.append hg,⟨⟨up,rank,?_,?_,?_,?_,?_⟩⟩⟩
  · rintro (i|j)
    · exact s.bound i
    · exact t.bound j
  · rintro (i|j)
    · apply le_trans _ (s.down i)
      change level _ (Option.map _ (s.up i)) ≤ _
      cases s.up i <;> exact Nat.le_refl _
    · apply le_trans _ (t.down j)
      change level _ (Option.map _ (t.up j)) ≤ _
      cases t.up j <;> exact Nat.le_refl _
  · rintro (i|j)
    · rw [sl]; exact s.link i
    · rw [sr]; exact t.link j
  · rintro (i|j)
    · rw [sl]; exact s.hit i
    · rw [sr]; exact t.hit j
  · rintro (i|i) (j|j) w ne hi hj
    · rw [sl,sl]; exact s.meet i j w (fun e => ne (congrArg Sum.inl e)) hi hj
    · rw [sl]; exact .inl (s.hit i w (over w ⟨_,hf.mem i,hi⟩ ⟨_,hg.mem j,hj⟩) hi)
    · rw [sr]; exact .inl (t.hit i w (over w ⟨_,hf.mem j,hj⟩ ⟨_,hg.mem i,hi⟩) hi)
    · rw [sr,sr]; exact t.meet i j w (fun e => ne (congrArg Sum.inr e)) hi hj

theorem join (h : Forest x y z u l k) (cover : ∀ r i, i = x r ∨ i = y r ∨ i = z r)
    (reg : ∀ t ∈ u::l, Function.Injective t.args) : Join (u::l) x y z k := by
  obtain ⟨I,f,hf,⟨s⟩⟩ := h
  obtain ⟨e,he⟩ := hf.cons u
  let parent : Option I → Option I := fun i => i.bind s.up
  let t : Tree (fun i => occ ((u::l).get i)) k := {
    root := e none
    parent := fun j => e (parent (e.symm j))
    depth := fun j => level s.rank (e.symm j)
    bound := by
      intro j
      cases e.symm j with
      | none => exact Nat.zero_le _
      | some i => exact s.bound i
    down := by
      intro j
      obtain ⟨_|i,rfl⟩ := e.surjective j
      · exact fun hn => False.elim (hn rfl)
      · simp only [Equiv.symm_apply_apply]
        intro _
        exact Nat.lt_succ_of_le (s.down i)
    meet := by
      intro i j w
      obtain ⟨i,rfl⟩ := e.surjective i
      obtain ⟨j,rfl⟩ := e.surjective j
      simp only [Equiv.symm_apply_apply,he,ne_eq,Equiv.apply_eq_iff_eq]
      rcases i with _|i <;> rcases j with _|j <;> intro ne hi hj
      · exact False.elim (ne rfl)
      · exact .inr ⟨by simp,s.hit j w hi hj⟩
      · exact .inl ⟨by simp,s.hit i w hj hi⟩
      · exact (s.meet i j w (fun eq => ne (congrArg some eq)) hi hj).imp
          (fun q => ⟨by simp,q⟩) (fun q => ⟨by simp,q⟩) }
  refine ⟨cover,reg,t,?_⟩
  intro j
  obtain ⟨_|i,rfl⟩ := e.surjective j
  · exact fun ne => False.elim (ne rfl)
  intro _
  simp only [t,Equiv.symm_apply_apply,he]
  obtain ⟨a,b,p⟩ := s.link i
  exact ⟨b,a,fun w hi hj => (p w hj hi).symm⟩

#print axioms nil
#print axioms mono
#print axioms unary
#print axioms rename
#print axioms cons
#print axioms append
#print axioms join
end Forest
end
end Bag.Raw.Width
