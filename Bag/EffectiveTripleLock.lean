import Bag.EffectiveTripleBase
import Bag.RawSafe

/- Weak connectivity by constant-on-atom cuts. A lock records the
   constraint induced on the public boundary and also ensures that no
   private component can detach from that boundary. -/
namespace Bag.Raw.Triple
open scoped Classical
noncomputable section
variable {R S V W J : Type} {a : R → Type} {c : S → Type} {b : ℕ}

def Agree (l : Body a V) (x : V → Bool) :=
  ∀ t ∈ l, ∀ i j, x (t.args i) = x (t.args j)

def Connected (l : Body a V) :=
  Nonempty V ∧ ∀ x, Agree l x → ∀ i j, x i = x j

def Lock (q : Open ternary V) (P : (V → Bool) → Prop) :=
  ∀ (x : V → Bool) (y : q.Y → Bool), Agree q.body (Sum.elim x y) →
    P x ∧ ∀ c, (∀ i, x i = c) → ∀ j, y j = c

theorem Lock.mono {q : Open ternary V} {P Q : (V → Bool) → Prop} (h : Lock q P)
    (f : ∀ x, P x → Q x) : Lock q Q := by
  intro x y e
  exact ⟨f _ (h x y e).1,(h x y e).2⟩

theorem Lock.join {q p : Open ternary V} {P Q : (V → Bool) → Prop}
    (h : Lock q P) (k : Lock p Q) : Lock (q.join p) (fun x => P x ∧ Q x) := by
  intro x y e
  have l := h x (y ∘ Sum.inl) (by
    rw [show Sum.elim x (y ∘ Sum.inl) = Sum.elim x y ∘ Sum.map id Sum.inl by
      funext v; cases v <;> rfl]
    exact fun _ hu => e _ (List.mem_append_left _ (List.mem_map_of_mem hu)))
  have r := k x (y ∘ Sum.inr) (by
    rw [show Sum.elim x (y ∘ Sum.inr) = Sum.elim x y ∘ Sum.map id Sum.inr by
      funext v; cases v <;> rfl]
    exact fun _ hu => e _ (List.mem_append_right _ (List.mem_map_of_mem hu)))
  refine ⟨⟨l.1,r.1⟩,?_⟩
  intro c a
  rintro (i|i)
  · exact l.2 _ a i
  · exact r.2 _ a i

theorem Lock.hide [Fintype J] {q : Open ternary (V ⊕ J)}
    {P : ((V ⊕ J) → Bool) → Prop} {Q : (V → Bool) → Prop}
    (h : Lock q P) (f : ∀ (x : V → Bool) (y : J → Bool), P (Sum.elim x y) →
      Q x ∧ ∀ c, (∀ i, x i = c) → ∀ j, y j = c) : Lock (hide q) Q := by
  intro x y e
  let z := Sum.elim x (y ∘ Sum.inl)
  have l := h z (y ∘ Sum.inr) (by
    rw [show Sum.elim z (y ∘ Sum.inr) = Sum.elim x y ∘ (Equiv.sumAssoc _ _ _) by
      funext v; rcases v with (_|_)|_ <;> rfl]
    exact fun _ hu => e _ (List.mem_map_of_mem hu))
  obtain ⟨d,g⟩ := f x _ l.1
  refine ⟨d,?_⟩
  intro c a
  have b : ∀ i, z i = c := by rintro (i|i); exact a i; exact g _ a i
  rintro (i|i)
  · exact g _ a i
  · exact l.2 _ b i

theorem lock_one (u v w : V) :
    Lock (one u v w) (fun x => x u = x v ∧ x v = x w) := by
  intro x y e
  exact ⟨⟨e _ List.mem_cons_self 0 1,e _ List.mem_cons_self 1 2⟩,fun _ _ i => Empty.elim i⟩

theorem lock_tag (w : Word b) (u : V) : Lock (tag w u) (fun _ => True) := by
  intro x y e
  refine ⟨trivial,?_⟩
  intro c h
  have aux (i : Fin (4*b)) : y (.inl i) = c := by
    have a := e (line w u i) (List.mem_ofFn.mpr ⟨i,rfl⟩) 2 1
    change y (.inl i) = Sum.elim x y (start w u i) at a
    obtain ⟨n,hn⟩ := i
    induction n with
    | zero => exact a.trans (by simp [start]; exact h _)
    | succ n ih =>
      have h' : n < 4*b := by omega
      have aux' := e (line w u ⟨n,h'⟩) (List.mem_ofFn.mpr ⟨_,rfl⟩) 2 1
      exact a.trans (by simpa [start] using ih h' aux')
  rintro (i|⟨v,j,rfl⟩)
  · exact aux i
  · exact (e (line w u j) (List.mem_ofFn.mpr ⟨j,rfl⟩) 0 2).trans (aux j)

theorem lock_value (w : Word b) (i : V) : Lock (value w i) (fun _ => True) := by
  have h (i j : V ⊕ Unit) :
      Lock (hide (one (.inr ()) (.inl i) (.inl j))) (fun x => x i = x j) := by
    refine Lock.hide (lock_one _ _ _) ?_
    rintro x y ⟨a,b⟩
    exact ⟨b,fun _ g ⟨⟩ => a.trans (g i)⟩
  refine Lock.hide (Lock.join (h _ _) (lock_tag _ _)) ?_
  rintro x y ⟨a,_⟩
  exact ⟨trivial,fun _ g ⟨⟩ => a.symm.trans (g i)⟩

theorem lock_pair (w : Word b) (i j : V) :
    Lock (pair w i j) (fun x => x i = x j) := by
  refine Lock.hide (Lock.join (lock_one _ _ _) (lock_tag _ _)) ?_
  rintro x y ⟨⟨a,b⟩,_⟩
  exact ⟨a,fun _ g ⟨⟩ => b.symm.trans (g j)⟩

theorem lock_chain (l r : Word b) (i j k : V) :
    Lock (chain l r i j k) (fun x => x i = x j ∧ x k = x j) := by
  refine Lock.hide (Lock.join
    (Lock.join (lock_one _ _ _) (lock_tag _ _))
    (Lock.join (lock_one _ _ _) (Lock.join (lock_one _ _ _) (lock_tag _ _)))) ?_
  rintro x y ⟨⟨⟨a,p⟩,_⟩,_,⟨d,q⟩,_⟩
  refine ⟨⟨a,d⟩,?_⟩
  intro c g
  rintro (_|_)
  · exact p.symm.trans (g j)
  · exact q.symm.trans (g j)

theorem lock_branch (m : Layout a) (t : R) :
    Lock (branch m t) (fun x => ∀ i j, x i = x j) := by
  simp only [branch]
  split
  next e =>
    refine Lock.mono (Lock.join (Lock.join (lock_value _ _) (lock_value _ _))
      (lock_pair _ _ _)) ?_
    rintro x ⟨_,g⟩
    have h (i) : x i = x (m.y t) := by
      rcases m.cover t i with rfl|rfl|rfl <;> first | rfl | exact g | rwa [← e]
    exact fun i j => (h i).trans (h j).symm
  next =>
    refine Lock.mono (Lock.join (Lock.join (lock_value _ _) (lock_value _ _))
      (Lock.join (lock_value _ _) (lock_chain _ _ _ _ _))) ?_
    rintro x ⟨_,_,g,k⟩
    have h (i) : x i = x (m.y t) := by
      rcases m.cover t i with rfl|rfl|rfl <;> first | rfl | assumption
    exact fun i j => (h i).trans (h j).symm

theorem lock_all (m : Layout a) (l : Body a V) :
    Lock (Open.each (fun t : Atom a V => Gadget.wire (branch m t.sym) t.args) l)
      (Agree l) := by
  induction l with
  | nil => exact fun _ _ _ => ⟨fun _ h => (List.not_mem_nil h).elim,fun _ _ i => Empty.elim i⟩
  | cons u l ih =>
    have h : Lock (Gadget.wire (branch m u.sym) u.args)
        (fun x => ∀ i j, x (u.args i) = x (u.args j)) := by
      intro x y e
      change (branch m u.sym).Y → Bool at y
      have t := lock_branch m u.sym (x ∘ u.args) y (by
        rw [show Sum.elim (x ∘ u.args) y = Sum.elim x y ∘ Sum.map u.args id by
          funext v; cases v <;> rfl]
        exact fun _ hu => e _ (List.mem_map_of_mem hu))
      exact ⟨t.1,fun c g => t.2 _ (fun _ => g _)⟩
    refine Lock.mono (Lock.join h ih) ?_
    rintro x ⟨a,b⟩ v h
    rcases List.mem_cons.mp h with rfl|h
    · exact a
    · exact b v h

theorem connected (m : Layout a) (q : CQ a) (hq : Connected q.body) :
    Connected (Gadget.expand (branch m) q).body := by
  let o := Open.each (fun t : Atom a q.V => Gadget.wire (branch m t.sym) t.args) q.body
  obtain ⟨⟨v⟩,h⟩ := hq
  refine ⟨⟨.inl v⟩,?_⟩
  intro x e
  have a := lock_all m q.body (x ∘ Sum.inl) (x ∘ Sum.inr) (by
    rw [show Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x by funext i; cases i <;> rfl]
    exact e)
  have eq (i : q.V) : x (.inl i) = x (.inl v) := h _ a.1 i v
  have all (i : q.V ⊕ o.Y) : x i = x (.inl v) := by
    rcases i with i|j
    · exact eq i
    · exact a.2 _ eq j
  exact fun i j => (all i).trans (all j).symm

theorem lock_safe {q : Open ternary V} {P : (V → Bool) → Prop} (h : Lock q P) :
    q.Safe := by
  intro i
  by_contra hn
  let y : q.Y → Bool := fun j => decide (j = i)
  let x : V → Bool := fun _ => false
  have eq (u) (hu : u ∈ q.body) (k : Fin 3) : Sum.elim x y (u.args k) = false := by
    cases e : u.args k with
    | inl => rfl
    | inr j =>
      have ne : j ≠ i := by rintro rfl; exact hn ⟨u,hu,k,e⟩
      simp [y,ne]
  have t := h x y (fun u hu k l => (eq u hu k).trans (eq u hu l).symm)
  have g := t.2 false (fun _ => rfl) i
  simp [y] at g

theorem total_branch (m : Layout a) (t : R) : (branch m t).Total := by
  intro i
  by_contra hn
  let x : a t → Bool := fun j => decide (j = i)
  let y : (branch m t).Y → Bool := fun _ => false
  have eq (u) (hu : u ∈ (branch m t).body) (k : Fin 3) :
      Sum.elim x y (u.args k) = false := by
    cases e : u.args k with
    | inr => rfl
    | inl j =>
      have ne : j ≠ i := by rintro rfl; exact hn ⟨u,hu,k,e⟩
      simp [x,ne]
  have g := (lock_branch m t x y (fun u hu k l => (eq u hu k).trans (eq u hu l).symm)).1
  have c (j : a t) : j = i := by simpa [x] using g j i
  exact m.xy t ((c _).trans (c _).symm)

theorem total_each (m : Layout a) {l : Body a V} {v : V} (h : Body.Uses l v) :
    Body.Uses (Open.each (fun t : Atom a V => Gadget.wire (branch m t.sym) t.args) l).body
      (Sum.inl v) := by
  induction l with
  | nil => obtain ⟨_,e,_⟩ := h; cases e
  | cons u l ih =>
    obtain ⟨w,hw,i,rfl⟩ := h
    rcases List.mem_cons.mp hw with rfl|k
    · let q := Gadget.wire (branch m w.sym) w.args
      let p := Open.each (fun t : Atom a V => Gadget.wire (branch m t.sym) t.args) l
      have g : Body.Uses q.body (Sum.inl (w.args i)) :=
        (total_branch m w.sym i).rename (Sum.map w.args id)
      exact (g.rename (Sum.map id (@Sum.inl q.Y p.Y))).left _
    · let q := Gadget.wire (branch m u.sym) u.args
      let p := Open.each (fun t : Atom a V => Gadget.wire (branch m t.sym) t.args) l
      exact ((ih ⟨w,k,i,rfl⟩).rename (Sum.map id (@Sum.inr q.Y p.Y))).right _

theorem safe (m : Layout a) (q : CQ a) (hq : q.Safe) :
    (Gadget.expand (branch m) q).Safe :=
  (lock_safe (lock_all m q.body)).close (fun v => total_each m (hq v))

#print axioms lock_branch
#print axioms connected
#print axioms safe
end
end Bag.Raw.Triple
