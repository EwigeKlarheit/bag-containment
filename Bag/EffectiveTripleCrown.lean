import Bag.EffectiveTripleGraft
namespace Bag.Raw.Triple
open Width
open scoped Classical
noncomputable section
variable {V W J : Type} {k h : ℕ}

def Top (L : List V) (x : V ⊕ W) := ∃ i ∈ L, x = .inl i

def Has (q : Open ternary V) (L : List V) :=
  ∃ u ∈ q.body, ∀ i ∈ L, occ u (.inl i)

def Crown (q : Open ternary V) (L S : List V) (k : ℕ) :=
  (∀ v, Body.Uses q.body (.inl v) → v ∈ S) ∧ Rose q.body (Top L) k

variable {q p : Open ternary V} {L S R T C : List V}

theorem Has.left (a : Has q C) (p : Open ternary V) : Has (q.join p) C := by
  obtain ⟨u,hu,h⟩ := a
  exact ⟨_,List.mem_append_left _ (List.mem_map_of_mem hu),
    fun i hi => occ_map (f:=Sum.map id (@Sum.inl q.Y p.Y)) (h i hi)⟩

theorem Has.right (a : Has q C) (p : Open ternary V) : Has (p.join q) C := by
  obtain ⟨u,hu,h⟩ := a
  exact ⟨_,List.mem_append_right _ (List.mem_map_of_mem hu),
    fun i hi => occ_map (f:=Sum.map id (@Sum.inr p.Y q.Y)) (h i hi)⟩

theorem Has.hide [Fintype J] {q : Open ternary (V ⊕ J)} {E : List (V ⊕ J)}
    (a : Has q E) (g : ∀ i ∈ C, Sum.inl i ∈ E) : Has (hide q) C := by
  obtain ⟨u,hu,h⟩ := a
  exact ⟨_,List.mem_map_of_mem hu,fun i hi => occ_map (f:=Equiv.sumAssoc _ _ _) (h _ (g i hi))⟩

theorem has_one (x y z : V) : Has (one x y z) [x,y,z] := by
  refine ⟨_,List.mem_cons_self,?_⟩
  intro i e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

theorem pull_uses {f : V → W} {l : Body ternary V} {w : W}
    (h : Body.Uses (l.map (Atom.rename f)) w) : ∃ v, Body.Uses l v ∧ f v = w := by
  obtain ⟨u,hu,g⟩ := h
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
  obtain ⟨v,hv,e⟩ := occ_rename.mp g
  exact ⟨v,⟨_,ht,hv⟩,e⟩

theorem Crown.support (a : Crown q L S k) (b : Crown p R T h)
    (v : V) (e : Body.Uses (q.join p).body (.inl v)) : v ∈ S++T := by
  obtain ⟨u,hu,hu'⟩ := e
  rcases List.mem_append.mp hu with g|g
  · obtain ⟨w,hw,eq⟩ := pull_uses (l:=q.body) (f:=Sum.map id (@Sum.inl q.Y p.Y))
      (w:=.inl v) ⟨u,g,hu'⟩
    obtain rfl := exposed _ eq
    exact List.mem_append_left _ (a.1 _ hw)
  · obtain ⟨w,hw,eq⟩ := pull_uses (l:=p.body) (f:=Sum.map id (@Sum.inr q.Y p.Y))
      (w:=.inl v) ⟨u,g,hu'⟩
    obtain rfl := exposed _ eq
    exact List.mem_append_right _ (b.1 _ hw)

theorem Crown.join (a : Crown q L S k) (b : Crown p R T h)
    (f : q.Y → W) (g : p.Y → W) (fi : Function.Injective f) (gi : Function.Injective g)
    (ne : ∀ i j, f i ≠ g j) (ch : Has q C)
    (meet : ∀ i, i ∈ S → i ∈ T → i ∈ C ∧ i ∈ R) :
    Rose (q.body.map (Atom.rename (Sum.map id f)) ++
      p.body.map (Atom.rename (Sum.map id g))) (Top L) (k+h+1) := by
  have l : Rose (q.body.map (Atom.rename (Sum.map id f))) (Top L) k := by
    refine a.2.rename (Function.injective_id.sumMap fi) ?_
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨.inl i,⟨i,hi,rfl⟩,rfl⟩
  have r : Rose (p.body.map (Atom.rename (Sum.map id g))) (Top R) h := by
    refine b.2.rename (Function.injective_id.sumMap gi) ?_
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨.inl i,⟨i,hi,rfl⟩,rfl⟩
  obtain ⟨u,hu,m⟩ := ch
  refine Rose.join l r (List.mem_map_of_mem hu) ?_
  intro v hv hw
  obtain ⟨i,hi,rfl⟩ := pull_uses hv
  obtain ⟨j,hj,e⟩ := pull_uses hw
  rcases i with i|i <;> rcases j with j|j
  · obtain rfl := Sum.inl.inj e
    obtain ⟨c,d⟩ := meet _ (a.1 _ hi) (b.1 _ hj)
    exact ⟨occ_map (f:=Sum.map id f) (m _ c),⟨_,d,rfl⟩⟩
  · cases e
  · cases e
  · exact (ne i j (Sum.inr.inj e.symm)).elim

theorem Crown.left (a : Crown q L S k) (b : Crown p R T h)
    (ch : Has q C) (meet : ∀ i, i ∈ S → i ∈ T → i ∈ C ∧ i ∈ R) :
    Crown (q.join p) L (S++T) (k+h+1) :=
  ⟨a.support b,a.join b _ _ Sum.inl_injective Sum.inr_injective (by simp) ch meet⟩

theorem Crown.right (a : Crown q L S k) (b : Crown p R T h)
    (ch : Has p C) (meet : ∀ i, i ∈ T → i ∈ S → i ∈ C ∧ i ∈ L) :
    Crown (q.join p) R (S++T) (h+k+1) :=
  ⟨a.support b,(b.join a _ _ Sum.inr_injective Sum.inl_injective (by simp) ch meet).flip⟩

theorem Crown.hide [Fintype J] {q : Open ternary (V ⊕ J)} {E F : List (V ⊕ J)}
    (a : Crown q E F k) (g : ∀ i ∈ L, Sum.inl i ∈ E) (r : ∀ i, Sum.inl i ∈ F → i ∈ S) :
    Crown (hide q) L S k := by
  let e := Equiv.sumAssoc V J q.Y
  constructor
  · intro i hi
    obtain ⟨v,hv,t⟩ := pull_uses (f:=e) (l:=q.body) (w:=.inl i) hi
    have eq : v = .inl (.inl i) := e.injective t
    subst v; exact r _ (a.1 _ hv)
  · refine a.2.rename e.injective ?_
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨.inl (.inl i),⟨_,g _ hi,rfl⟩,rfl⟩

theorem Crown.adjust (a : Crown q L S k) (l : ∀ i ∈ R, i ∈ L)
    (s : ∀ i ∈ S, i ∈ T) (le : k ≤ h) : Crown q R T h := by
  refine ⟨fun i e => s i (a.1 _ e),?_⟩
  intro nd
  obtain ⟨I,fin,f,t,mem,inj,r⟩ := a.2 nd
  refine ⟨I,fin,f,{t with bound := fun i => (t.bound i).trans le},mem,inj,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  exact r _ ⟨_,l _ hi,rfl⟩

def shift (q p r : Open ternary V) :
    V ⊕ (q.join (p.join r)).Y → V ⊕ ((q.join p).join r).Y :=
  Sum.map id (Equiv.sumAssoc q.Y p.Y r.Y).symm

theorem reassoc (q p r : Open ternary V) :
    ((q.join p).join r).body =
    (q.join (p.join r)).body.map (Atom.rename (shift q p r)) := by
  simp only [Open.join,List.map_append,List.map_map,List.append_assoc]
  congr 1
  · apply List.map_congr_left
    intro u _
    cases u with
    | mk t args =>
      simp only [Atom.rename,Function.comp_apply]
      congr 1
      funext i; simp only [Function.comp_apply]; cases e : args i <;> rfl
  congr 1 <;> apply List.map_congr_left <;> intro u _ <;> cases u with
  | mk t args =>
    simp only [Atom.rename,Function.comp_apply]
    congr 1
    funext i; simp only [Function.comp_apply]; cases e : args i <;> rfl

theorem Crown.assoc {r : Open ternary V} (a : Crown (q.join (p.join r)) L S k) :
    Crown ((q.join p).join r) L S k := by
  constructor
  · intro i hi
    rw [reassoc] at hi
    obtain ⟨v,hv,t⟩ := pull_uses hi
    have eq : v = .inl i := exposed (Equiv.sumAssoc q.Y p.Y r.Y).symm t
    subst v; exact a.1 _ hv
  · rw [reassoc]
    refine a.2.rename (Function.injective_id.sumMap (Equiv.sumAssoc _ _ _).symm.injective) ?_
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨.inl i,⟨i,hi,rfl⟩,rfl⟩

#print axioms Crown.assoc
#print axioms Crown.left
#print axioms Crown.right
end
end Bag.Raw.Triple
