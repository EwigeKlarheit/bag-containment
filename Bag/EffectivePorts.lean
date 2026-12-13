import Bag.EffectiveWalking

/- A separate port for every (relation,argument) pair. Each positive
   occurrence of a tuple in the input has its own level-four vertex. -/
namespace Bag.Raw.Corridor
open scoped Classical
noncomputable section
variable {R P W D : Type} {a : R → Type}

def center (q : Open binary (P ⊕ Unit)) : Open binary P where
  Y := Unit ⊕ q.Y
  body := q.body.map (Atom.rename (Equiv.sumAssoc _ _ _))

theorem eval_center [Fintype D] (q : Open binary (P ⊕ Unit))
    (d : Input binary D) (x : P → D) :
    (center q).eval d x = ∑ v : D, q.eval d (Sum.elim x (fun _ => v)) := by
  let e : ((center q).Y → D) ≃ D × (q.Y → D) :=
    (Equiv.sumArrowEquivProdArrow Unit q.Y D).trans
      (Equiv.prodCongr (Equiv.funUnique Unit D) (Equiv.refl _))
  let g := fun z : D × (q.Y → D) =>
    Body.wt q.body d (Sum.elim (Sum.elim x (fun _ => z.1)) z.2)
  rw [show (∑ v : D, q.eval d (Sum.elim x (fun _ => v))) = ∑ z, g z from
    (Fintype.sum_prod_type g).symm]
  refine Fintype.sum_equiv e _ g fun y => ?_
  simp only [center,Body.wt_rename,g]
  congr 1
  funext v
  rcases v with (u|⟨⟩)|z <;> rfl

structure Layout {R : Type} (a : R → Type) where
  h : ℕ
  b : ℕ
  tag : (Σ r, a r) ↪ Fin (b+1)
  ports : ∀ r, List (a r)
  all : ∀ r i, i ∈ ports r
  positive : ∀ r, Nonempty (a r)

abbrev Fact (d : Input a D) := Σ r, Σ x : a r → D, Fin (d r x)
abbrev Wire (d : Input a D) := Σ f : Fact d, a f.1

def label {d : Input a D} (t : Wire d) : Σ r, a r := ⟨t.1.1,t.2⟩

def ends (u v : W) (b : Bool) : W := if b then v else u

variable (m : Layout a) (d : Input a D)

def model : Network D (Fact d) (Wire d) (len m.h m.b) where
  src := fun t => t.1.2.1 t.2
  dst := Sigma.fst
  way := fun t => band m.h (m.tag (label t))

abbrev Domain (m : Layout a) (d : Input a D) := Node D (Fact d) (Wire d) (len m.h m.b)

def rays (r : R) (i : a r) : Open binary (a r ⊕ Unit) :=
  Gadget.wire (arm (band m.h (m.tag ⟨r,i⟩))) (ends (.inl i) (.inr ()))

def branch : Gadget.Family a binary :=
  fun r => center (Open.each (rays m r) (m.ports r))

def Registered (r : R) (i : a r) (u v : Domain m d) : Prop :=
  ∃ (x : a r → D) (k : Fin (d r x)),
    u = .inl (x i) ∧ v = .inr (.inl ⟨r,x,k⟩)

theorem port_code (r : R) (i : a r) (u v : Domain m d) (t : Wire d)
    (h : Fits (model m d) (band m.h (m.tag ⟨r,i⟩)) (ends u v) t) :
    (⟨r,i⟩ : Σ r, a r) = label t :=
  m.tag.injective (unique_band m.h _ _ h.2.2)

theorem unique_port (r : R) (i : a r) (u v : Domain m d) :
    ∀ t w, Fits (model m d) (band m.h (m.tag ⟨r,i⟩)) (ends u v) t →
      Fits (model m d) (band m.h (m.tag ⟨r,i⟩)) (ends u v) w → t = w := by
  rintro ⟨f,j⟩ ⟨g,k⟩ p q
  have eq : f = g := Sum.inl.inj (Sum.inr.inj (p.2.1.symm.trans q.2.1))
  subst g
  have ij := (port_code m d _ _ _ _ _ p).symm.trans (port_code m d _ _ _ _ _ q)
  have jk : j = k := eq_of_heq (Sigma.mk.inj ij).2
  rw [jk]

theorem port_iff (r : R) (i : a r) (u v : Domain m d) :
    (∃ t, Fits (model m d) (band m.h (m.tag ⟨r,i⟩)) (ends u v) t) ↔
    Registered m d r i u v := by
  constructor
  · rintro ⟨⟨⟨s,x,k⟩,j⟩,h⟩
    have eq := port_code m d _ _ _ _ _ h
    change (⟨r,i⟩ : Σ r, a r) = ⟨s,j⟩ at eq
    cases eq
    exact ⟨x,k,h.1,h.2.1⟩
  · rintro ⟨x,k,rfl,rfl⟩
    exact ⟨⟨⟨r,x,k⟩,i⟩,rfl,rfl,fun _ _ => rfl⟩

#print axioms eval_center
#print axioms unique_port
#print axioms port_iff
end
end Bag.Raw.Corridor
