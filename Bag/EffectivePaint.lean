import Bag.EffectiveNetwork

/- Local certificates for long subdivisions. Interior vertices have at
   most one neighbour on each side. Only the two extreme ranks may be
   shared by different pieces. -/
namespace Bag.Raw.Corridor
noncomputable section
variable {V W P : Type} {n : ℕ}

structure Shade (n : ℕ) where
  r : ℕ
  l : ℕ
  height : l ≤ 4
  range : r ≤ n+2
  first : l = 0 → r = 0
  last : l = 4 → r = n+2
  low : r ≤ 3 → l < 3
  high : n+2 ≤ r+3 → 1 < l

def End (z : Shade n) := z.r = 0 ∨ z.r = n+2

abbrev Arc (V : Type) := Atom binary V
abbrev Edges (V : Type) := Body binary V

structure Painted (s : V → Shade n) (b : Edges V) : Prop where
  nd : b.Nodup
  orient : ∀ a ∈ b, (s (a.args true)).l = (s (a.args false)).l + 1
  stride : ∀ a ∈ b, ∀ i : Bool, (s (a.args i)).r + 1 = (s (a.args (!i))).r ∨
    (s (a.args (!i))).r + 1 = (s (a.args i)).r
  localize : ∀ a ∈ b, ∀ c ∈ b, ∀ i j : Bool, a.args i = c.args j →
    ¬ End (s (a.args i)) → (s (a.args (!i))).r = (s (c.args (!j))).r →
    a.args (!i) = c.args (!j)

namespace Painted
variable {s : V → Shade n} {b c : Edges V}

theorem mono (f : V → W) (hf : Function.Injective f) :
    Function.Injective (Atom.rename (ar:=binary) f) := by
  rintro ⟨⟨⟩,a⟩ ⟨⟨⟩,b⟩ h
  have eq : f ∘ a = f ∘ b := congrArg (fun t : Arc W => (fun i : Bool => t.args i)) h
  rw [show a = b from funext (fun i => hf (congrFun eq i))]

theorem rename (h : Painted s b) (t : W → Shade n)
    (f : V → W) (hf : Function.Injective f) (e : ∀ x, t (f x) = s x) :
    Painted t (b.map (Atom.rename f)) := by
  refine ⟨h.nd.map (mono f hf),?_,?_,?_⟩
  · intro u hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    simpa only [Atom.rename,Function.comp_apply,e] using h.orient a ha
  · intro u hu i
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    simpa only [Atom.rename,Function.comp_apply,e] using h.stride a ha i
  · intro u hu w hw i j eq ne he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw
    simp only [Atom.rename,Function.comp_apply,e] at eq ne he ⊢
    exact congrArg f (h.localize _ ha _ hc i j (hf eq) ne he)

theorem append (h : Painted s b) (k : Painted s c)
    (sep : ∀ a ∈ b, ∀ z ∈ c, ∀ i j : Bool, a.args i = z.args j → End (s (a.args i))) :
    Painted s (b ++ c) := by
  refine ⟨List.nodup_append.mpr ⟨h.nd,k.nd,?_⟩,?_,?_,?_⟩
  · rintro a ha _ hu rfl
    have x := sep _ ha _ hu false false rfl
    have y := sep _ ha _ hu true true rfl
    have eq := h.stride a ha false
    simp only [Bool.not_false] at eq
    unfold End at x y
    omega
  · exact fun a ha => (List.mem_append.mp ha).elim (h.orient a) (k.orient a)
  · exact fun a ha => (List.mem_append.mp ha).elim (h.stride a) (k.stride a)
  · intro a ha z hz i j eq ne e
    rcases List.mem_append.mp ha with p|p <;> rcases List.mem_append.mp hz with q|q
    · exact h.localize _ p _ q i j eq ne e
    · exact (ne (sep _ p _ q i j eq)).elim
    · exact (ne (eq.symm ▸ sep _ q _ p j i eq.symm)).elim
    · exact k.localize _ p _ q i j eq ne e

end Painted

def Art (u : P → Shade n) (q : Open binary P) : Prop :=
  ∃ t : q.Y → Shade n, Painted (Sum.elim u t) q.body

namespace Art
variable {u : P → Shade n} {q p : Open binary P}

theorem join (h : Art u q) (k : Art u p) (e : ∀ i, End (u i)) : Art u (q.join p) := by
  obtain ⟨x,h⟩ := h
  obtain ⟨y,k⟩ := k
  let t := Sum.elim u (Sum.elim x y)
  refine ⟨Sum.elim x y, (h.rename t (Sum.map id Sum.inl)
    (Sum.map_injective.mpr ⟨Function.injective_id,Sum.inl_injective⟩)
    (by rintro (_|_) <;> rfl)).append
    (k.rename t (Sum.map id Sum.inr)
      (Sum.map_injective.mpr ⟨Function.injective_id,Sum.inr_injective⟩)
      (by rintro (_|_) <;> rfl)) ?_⟩
  intro a ha z hz i j eq
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hz
  simp only [Atom.rename,Function.comp_apply] at eq ⊢
  cases hx : a.args i with
  | inl v => exact e v
  | inr v =>
    cases hy : z.args j <;> simp [hx,hy] at eq

theorem each {J : Type} (f : J → Open binary P) (l : List J)
    (a : ∀ j, Art u (f j)) (e : ∀ i, End (u i)) : Art u (Open.each f l) := by
  induction l with
  | nil =>
    refine ⟨Empty.elim,?_⟩
    refine ⟨List.nodup_nil,?_,?_,?_⟩ <;> intro i hi <;> cases hi
  | cons i l ih => exact (a i).join ih e

theorem center {q : Open binary (P ⊕ Unit)} {l : Unit → Shade n}
    (h : Art (Sum.elim u l) q) : Art u (Corridor.center q) := by
  obtain ⟨t,h⟩ := h
  exact ⟨Sum.elim l t,h.rename _ (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _).injective
    (by rintro ((_ | _)|_) <;> rfl)⟩

end Art
#print axioms Painted.rename
#print axioms Painted.append
#print axioms Art.each
#print axioms Art.center
end
end Bag.Raw.Corridor
