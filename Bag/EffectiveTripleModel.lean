import Bag.EffectiveTripleScore

/- A bag fact is a tuple with a distinct copy index. The two ports in a
   ternary row have the same owner; the connecting row enforces this even
   on tuples in which the values coincide. -/
namespace Bag.Raw.Triple
open scoped Classical
noncomputable section
variable {R D V : Type} {a : R → Type} (m : Layout a) (d : Input a D)

abbrev Fact := Σ t, Σ x : a t → D, Fin (d t x)
abbrev Socket := D ⊕ Fact d × Bool
abbrev Domain := Node D (Socket d) m.b

def pin (f : Fact d) (b : Bool) : Domain m d := port (.inr (f,b))

def role : Socket d → Role R
  | .inl _ => none
  | .inr (f,b) => some (f.1,b)

def feed (u : Domain m d) (v : D) : Socket d → Prop
  | .inl x => u = seed x ∧ v = x
  | .inr (⟨t,x,_⟩,false) => u = .inl (x (m.x t)) ∧ v = x (m.y t)
  | .inr (⟨t,x,k⟩,true) => m.x t ≠ m.z t ∧ v = x (m.y t) ∧
      (u = .inl (x (m.z t)) ∨ u = pin m d ⟨t,x,k⟩ false)

def model : Network D (Socket d) m.b := ⟨m.pos,m.code ∘ role d,feed m d⟩

theorem pin_inj (s : Bool) : Function.Injective (fun f => pin m d f s) := by
  intro f g e
  exact congrArg Prod.fst (Sum.inr.inj (port_inj e))

theorem hit_value (v u z : Domain m d) :
    Hit (model m d) (m.code none) u v z ↔
      ∃ x : D, v = .inl x ∧ z = port (.inl x) ∧ u = seed x := by
  constructor
  · rintro ⟨x,p,rfl,rfl,h,g⟩
    have e : role d p = none := m.code.injective g
    rcases p with y|p
    · obtain ⟨rfl,rfl⟩ := h
      exact ⟨_,rfl,rfl,rfl⟩
    · cases e
  · rintro ⟨x,rfl,rfl,rfl⟩
    exact ⟨x,.inl x,rfl,rfl,⟨rfl,rfl⟩,rfl⟩

theorem hit_left (t : R) (u v : D) (z : Domain m d) :
    Hit (model m d) (m.code (some (t,false))) (.inl u) (.inl v) z ↔
      ∃ (x : a t → D) (k : Fin (d t x)), z = pin m d ⟨t,x,k⟩ false ∧
        u = x (m.x t) ∧ v = x (m.y t) := by
  constructor
  · rintro ⟨a,p,e,rfl,h,g⟩
    obtain rfl := Sum.inl.inj e
    have q : role d p = some (t,false) := m.code.injective g
    rcases p with y|⟨⟨s,x,k⟩,b⟩
    · cases q
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj q)
    exact ⟨x,k,rfl,Sum.inl.inj h.1,h.2⟩
  · rintro ⟨x,k,rfl,rfl,rfl⟩
    exact ⟨_,.inr (⟨t,x,k⟩,false),rfl,rfl,⟨rfl,rfl⟩,rfl⟩

theorem hit_right (t : R) (u v : D) (z : Domain m d) :
    Hit (model m d) (m.code (some (t,true))) (.inl u) (.inl v) z ↔
      ∃ (x : a t → D) (k : Fin (d t x)), z = pin m d ⟨t,x,k⟩ true ∧
        m.x t ≠ m.z t ∧ u = x (m.z t) ∧ v = x (m.y t) := by
  constructor
  · rintro ⟨a,p,e,rfl,h,g⟩
    obtain rfl := Sum.inl.inj e
    have q : role d p = some (t,true) := m.code.injective g
    rcases p with y|⟨⟨s,x,k⟩,b⟩
    · cases q
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj q)
    obtain ⟨ne,hy,hz|hz⟩ := h
    · exact ⟨x,k,rfl,ne,Sum.inl.inj hz,hy⟩
    · cases hz
  · rintro ⟨x,k,rfl,ne,rfl,rfl⟩
    exact ⟨_,.inr (⟨t,x,k⟩,true),rfl,rfl,⟨ne,rfl,.inl rfl⟩,rfl⟩

theorem linked (f g : Fact d) (v : D)
    (h : Edge (model m d) (pin m d f false) (.inl v) (pin m d g true)) : f = g := by
  obtain ⟨t,x,k⟩ := g
  obtain ⟨_,_,e|e⟩ := (edge_at (model m d) _ v (.inr (⟨t,x,k⟩,true))).mp h
  · cases e
  exact pin_inj m d false e

theorem cover_eq (t : R) {x y : a t → D}
    (hx : x (m.x t) = y (m.x t)) (hy : x (m.y t) = y (m.y t))
    (hz : x (m.z t) = y (m.z t)) : x = y := by
  funext i
  rcases m.cover t i with e|e|e <;> rw [e] <;> assumption

theorem match_iff (t : R) (e : m.x t ≠ m.z t) (x : a t → D) (z : Domain m d × Domain m d) :
    Match (model m d) (m.code (some (t,false))) (m.code (some (t,true)))
      (.inl (x (m.x t))) (.inl (x (m.y t))) (.inl (x (m.z t))) z ↔
      ∃ k : Fin (d t x), z = (pin m d ⟨t,x,k⟩ false,pin m d ⟨t,x,k⟩ true) := by
  obtain ⟨u,v⟩ := z
  simp only [Match,hit_left,hit_right]
  constructor
  · rintro ⟨⟨y,i,rfl,hx,hy⟩,h,⟨w,j,rfl,_,hz,_⟩⟩
    have eq := linked m d _ _ _ h
    cases eq
    obtain rfl := cover_eq m t hx hy hz
    exact ⟨i,rfl⟩
  · rintro ⟨k,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨⟨x,k,rfl,rfl,rfl⟩,⟨.inr (⟨t,x,k⟩,true),rfl,⟨e,rfl,.inr rfl⟩⟩,
      ⟨x,k,rfl,e,rfl,rfl⟩⟩

theorem fact_inj (t : R) (x : a t → D) :
    Function.Injective (fun k : Fin (d t x) => (⟨t,x,k⟩ : Fact d)) := by
  intro i j eq; cases eq; rfl

theorem count_choices {n : ℕ} {U : Type} [Fintype U] (f : Fin n → U)
    (inj : Function.Injective f) (p : U → Prop) [DecidablePred p]
    (h : ∀ z, p z ↔ ∃ k, z = f k) : (∑ z, if p z then 1 else 0) = n := by
  refine Eq.trans ?_ (show (∑ _ : Fin n, (1 : ℕ)) = n by simp)
  symm
  refine Fintype.sum_of_injective f inj _ _ ?_ ?_
  · intro z hz
    apply if_neg; intro t
    obtain ⟨i,e⟩ := (h z).mp t
    exact hz ⟨i,e.symm⟩
  · exact fun k => (if_pos ((h _).mpr ⟨k,rfl⟩)).symm

variable [Fintype R] [Fintype D] [∀ t, Fintype (a t)]

theorem value_test (x : V → Domain m d) (i : V) :
    (value (m.code none) i).eval (table (model m d)) x =
      if x i ∈ Set.range Sum.inl then 1 else 0 := by
  rw [eval_value]
  split
  next h =>
    obtain ⟨v,hv⟩ := h
    rw [← hv]
    rw [Finset.sum_eq_single ((port (.inl v),seed v) : Domain m d × Domain m d)]
    · exact if_pos ((hit_value m d _ _ _).mpr ⟨v,rfl,rfl,rfl⟩)
    · intro z _ ne
      apply if_neg
      intro p
      obtain ⟨u,e,a,b⟩ := (hit_value m d _ _ _).mp p
      obtain rfl := Sum.inl.inj e
      exact ne (Prod.ext a b)
    · simp
  next h =>
    refine Finset.sum_eq_zero fun z _ => if_neg fun p => ?_
    obtain ⟨u,e,_⟩ := (hit_value m d _ _ _).mp p
    exact h ⟨u,e.symm⟩

theorem on_image (t : R) (x : a t → D) :
    Gadget.read (branch m) (table (model m d)) t (Sum.inl ∘ x) = d t x := by
  have ok (i : a t) : (value (m.code none) i).eval (table (model m d)) (Sum.inl ∘ x) = 1 :=
    (value_test m d _ _).trans (if_pos ⟨x i,rfl⟩)
  simp only [Gadget.read,branch,Open.eval_join,ok,one_mul]
  split
  next e =>
    rw [eval_pair]
    refine count_choices (fun k => pin m d ⟨t,x,k⟩ false)
      ((pin_inj m d false).comp (fact_inj d t x)) _ ?_
    intro z
    simp only [Function.comp_apply,hit_left]
    constructor
    · rintro ⟨y,k,rfl,hx,hy⟩
      obtain rfl := cover_eq m t hx hy (by rw [← e]; exact hx)
      exact ⟨k,rfl⟩
    · rintro ⟨k,rfl⟩; exact ⟨x,k,rfl,rfl,rfl⟩
  next e =>
    rw [Open.eval_join,ok,one_mul,eval_chain]
    exact count_choices (fun k => (pin m d ⟨t,x,k⟩ false,pin m d ⟨t,x,k⟩ true))
      (fun _ _ eq => fact_inj d t x (pin_inj m d false (congrArg Prod.fst eq)))
      _ (match_iff m d t e x)

theorem model_eq : Gadget.Realizes Sum.inl d (Gadget.read (branch m) (table (model m d))) := by
  refine ⟨Sum.inl_injective,on_image m d,?_⟩
  intro t x nz i
  by_contra h
  apply nz
  simp only [Gadget.read,branch,Open.eval_join,value_test]
  rcases m.cover t i with e|e|e <;> rw [e] at h
  · simp [h]
  · simp [h]
  · by_cases eq : m.x t = m.z t
    · rw [← eq] at h; simp [h]
    · simp [eq,Open.eval_join,value_test,h]

theorem faithful : Gadget.Faithful (branch m) := by
  intro X _ t
  exact ⟨Domain m t,inferInstance,table (model m t),Sum.inl,isSet _,model_eq m t⟩

theorem ternary_transfer (q p : CQ a) (hq : q.Safe) (hp : p.Safe) :
    ((Gadget.expand (branch m) q).Bag (Gadget.expand (branch m) p) ↔ q.Bag p) ∧
    ((Gadget.expand (branch m) q).SetInput (Gadget.expand (branch m) p) ↔ q.Bag p) :=
  Gadget.transfer _ (faithful m) q p hq hp

#print axioms match_iff
#print axioms model_eq
#print axioms faithful
#print axioms ternary_transfer
end
end Bag.Raw.Triple
