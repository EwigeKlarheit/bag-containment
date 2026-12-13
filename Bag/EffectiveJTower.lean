import Bag.EffectiveJData
namespace Bag.Effective.J
open scoped Classical
noncomputable section

def inner (i : V) := i ≠ 0 ∧ i ≠ 3
instance (i : V) : Decidable (inner i) := inferInstanceAs (Decidable (i ≠ 0 ∧ i ≠ 3))
abbrev Inside := {i // inner i}

def ports (i : V) : Bool ⊕ Inside :=
  if h : inner i then .inr ⟨i,h⟩ else if i = 0 then .inl false else .inl true

@[simp] theorem pub0 : ports 0 = .inl false := rfl
@[simp] theorem pub3 : ports 3 = .inl true := rfl
@[simp] theorem tab (i : Inside) : ports i.val = .inr i := by
  unfold ports; rw [dif_pos i.property]

theorem hide : ∀ i j, adj i j → inner i ∨ inner j := by decide +kernel

structure Pattern (A B : Type) where
  p : B → Bool → A
  ne : ∀ b, p b false ≠ p b true

abbrev Place (A B : Type) := A ⊕ B × Inside
variable {A B : Type} (s : Pattern A B)

def lay (b : B) : V → Place A B :=
  Sum.elim (Sum.inl ∘ s.p b) (fun i => .inr (b,i)) ∘ ports

@[simp] theorem lay_in (b : B) (i : Inside) : lay s b i.val = .inr (b,i) := by
  simp [lay]

theorem lay_inj (b : B) : Function.Injective (lay s b) := by
  let back : Place A B → V :=
    Sum.elim (fun x => if x = s.p b false then 0 else 3) (fun t => t.2.val)
  apply (show Function.LeftInverse back (lay s b) from ?_).injective
  intro i
  by_cases h : inner i
  · rw [show lay s b i = .inr (b,⟨i,h⟩) from lay_in s b ⟨i,h⟩]
    rfl
  have e : i = 0 ∨ i = 3 := by unfold inner at h; tauto
  rcases e with rfl|rfl <;> simp [back,lay,(s.ne b).symm]

def joined (x y : Place A B) := ∃ b i j, adj i j ∧ lay s b i = x ∧ lay s b j = y

theorem turn {x y} (h : joined s x y) : joined s y x := by
  obtain ⟨b,i,j,h,e,f⟩ := h
  exact ⟨b,j,i,sym h,f,e⟩

theorem no_loop (x) : ¬ joined s x x := by
  rintro ⟨b,i,j,h,e,f⟩
  obtain rfl := lay_inj s b (e.trans f.symm)
  exact loop _ h

theorem match_id {b c : B} {i j : V} (h : inner i) (e : lay s b i = lay s c j) :
    b = c := by
  rw [show lay s b i = .inr (b,⟨i,h⟩) from lay_in s b ⟨i,h⟩] at e
  unfold lay at e
  simp only [Function.comp_apply] at e
  cases x : ports j <;> rw [x] at e
  · cases e
  · exact congrArg Prod.fst (Sum.inr.inj e)

theorem home {b : B} {i : V} (h : inner i) {z} (e : joined s (lay s b i) z) :
    z ∈ Set.range (lay s b) := by
  obtain ⟨c,j,k,_,u,rfl⟩ := e
  obtain rfl := match_id s h u.symm
  exact ⟨k,rfl⟩

theorem inside_adj (b : B) (i j : V) (h : joined s (lay s b i) (lay s b j)) : adj i j := by
  obtain ⟨c,k,l,hk,e,f⟩ := h
  have cb : c = b := (hide _ _ hk).elim (fun u => match_id s u e) (fun u => match_id s u f)
  subst c
  rwa [← lay_inj _ _ e,← lay_inj _ _ f]

theorem triangle {b : B} {x y z : Place A B}
    (hx : x ∈ Set.range (lay s b)) (hy : y ∈ Set.range (lay s b))
    (xy : joined s x y) (xz : joined s x z) (yz : joined s y z) :
    z ∈ Set.range (lay s b) := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact (hide _ _ (inside_adj s b i j xy)).elim (fun u => home s u xz) (fun u => home s u yz)

theorem captured (f : V → Place A B) (h : ∀ i j, adj i j → joined s (f i) (f j)) :
    ∃ b, f = lay s b := by
  obtain ⟨b,i,j,_,e,t⟩ := h 0 1 (by decide)
  have u0 : f 0 ∈ Set.range (lay s b) := ⟨i,e⟩
  have u1 : f 1 ∈ Set.range (lay s b) := ⟨j,t⟩
  have u2 := triangle s u0 u1 (h _ _ (by decide)) (h _ 2 (by decide)) (h _ _ (by decide))
  have u3 := triangle s u1 u2 (h _ _ (by decide)) (h _ 3 (by decide)) (h _ _ (by decide))
  have u4 := triangle s u1 u3 (h _ _ (by decide)) (h _ 4 (by decide)) (h _ _ (by decide))
  have u5 := triangle s u1 u4 (h _ _ (by decide)) (h _ 5 (by decide)) (h _ _ (by decide))
  have u6 := triangle s u1 u5 (h _ _ (by decide)) (h _ 6 (by decide)) (h _ _ (by decide))
  have u7 := triangle s u5 u6 (h _ _ (by decide)) (h _ 7 (by decide)) (h _ _ (by decide))
  have u8 := triangle s u6 u7 (h _ _ (by decide)) (h _ 8 (by decide)) (h _ _ (by decide))
  have all (i : V) : f i ∈ Set.range (lay s b) := by fin_cases i <;> assumption
  choose g hg using all
  have eq := rigid g (fun v w t => inside_adj s b _ _ (by rw [hg,hg]; exact h _ _ t))
  exact ⟨b,funext fun v => (hg v).symm.trans (congrArg _ (eq v))⟩

#print axioms no_loop
#print axioms captured
end
end Bag.Effective.J
