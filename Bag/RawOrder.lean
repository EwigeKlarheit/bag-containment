import Bag.RawSafe

/- An explicit running-intersection certificate for the LIST of atoms.
   The auxiliary predicate below also tracks a virtual root and an optional
   new tag column. The final definition of alpha-acyclicity uses neither. -/
namespace Bag.Raw
open scoped Classical
noncomputable section
variable {R V W : Type} {ar : R → Type}

def Atom.At (a : Atom ar V) (v : V) := ∃ i, a.args i = v

theorem Atom.At.rename {a : Atom ar V} {v : V} (h : a.At v) (f : V → W) :
    (a.rename f).At (f v) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i,rfl⟩

namespace Body
variable {b c : Body ar V} {a : Atom ar V} {v : V}

theorem Uses.append_iff : Uses (b ++ c) v ↔ Uses b v ∨ Uses c v := by
  constructor
  · rintro ⟨a,h,s⟩
    exact (List.mem_append.mp h).elim (fun h => .inl ⟨a,h,s⟩) (fun h => .inr ⟨a,h,s⟩)
  exact fun h => h.elim (fun p => p.left _) (fun p => p.right _)

theorem Uses.of_rename {f : V → W} (inj : Function.Injective f)
    (h : Uses (b.map (Atom.rename f)) (f v)) : Uses b v := by
  obtain ⟨a,h,i,e⟩ := h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  exact ⟨x,hx,i,inj e⟩

/-- Running intersection in occurrence order. Every atom after the first
    has an earlier parent containing all its previously seen variables. -/
def Running (b : Body ar V) := ∀ l a r, b = l ++ a :: r →
  l = [] ∨ ∃ c ∈ l, ∀ v, a.At v → Uses l v → c.At v

/-- Treat P as variables at a virtual root preceding the body. If a new
    edge is attached to a real parent and marked T, so is the parent.
    This makes it possible to add a common column exactly on T atoms. -/
def Guarded (T : R → Prop) (P : V → Prop) (b : Body ar V) :=
  ∀ l a r, b = l ++ a :: r →
    (∀ v, a.At v → Uses l v → P v) ∨
    ∃ c ∈ l, (T a.sym → T c.sym) ∧ ∀ v, a.At v → (Uses l v ∨ P v) → c.At v

variable {T : R → Prop} {P : V → Prop} {Q : W → Prop}

theorem Guarded.nil : Guarded T P ([] : Body ar V) := by
  intro l a r e
  exact False.elim (List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil a r) e.symm)

theorem Guarded.single : Guarded T P [a] := by
  intro l b r e
  rcases List.append_eq_cons_iff.mp e.symm with h | ⟨l',_,h⟩
  · left
    rw [h.1]
    rintro v _ ⟨_,m,_⟩
    exact False.elim (List.not_mem_nil m)
  exact False.elim (List.append_ne_nil_of_right_ne_nil l' (List.cons_ne_nil b r) h.symm)

theorem Guarded.rename (h : Guarded T P b) (f : V → W) (inj : Function.Injective f)
    (pub : ∀ v, P v ↔ Q (f v)) : Guarded T Q (b.map (Atom.rename f)) := by
  intro l a r e
  obtain ⟨u,t,eq,rfl,e'⟩ := List.map_eq_append_iff.mp e
  obtain ⟨z,w,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp e'
  rcases h u z w eq with root | ⟨c,hc,tag,p⟩
  · left
    rintro _ ⟨i,rfl⟩ used
    exact (pub _).mp (root _ ⟨i,rfl⟩ (used.of_rename inj))
  right
  refine ⟨_,List.mem_map_of_mem hc,tag,?_⟩
  rintro _ ⟨i,rfl⟩ used
  exact (p _ ⟨i,rfl⟩ (used.imp (Uses.of_rename inj) (pub _).mpr)).rename f

/-- Two fragments may share arbitrary root variables, but no private ones. -/
theorem Guarded.append (h : Guarded T P b) (k : Guarded T P c)
    (common : ∀ v, Uses b v → Uses c v → P v) : Guarded T P (b ++ c) := by
  intro l a r e
  rcases List.append_eq_append_iff.mp e with ⟨u,rfl,rfl⟩ | ⟨u,e',e''⟩
  · have old (v) (hv : a.At v) : Uses (u ++ a :: r) v :=
      ⟨a,List.mem_append_right _ List.mem_cons_self,hv⟩
    rcases k u a r rfl with root | ⟨d,hd,tag,p⟩
    · left
      intro v hv hu
      exact (Uses.append_iff.mp hu).elim (fun z => common _ z (old v hv)) (root _ hv)
    right
    refine ⟨d,List.mem_append_right _ hd,tag,?_⟩
    intro v hv hu
    apply p v hv
    rcases hu with hu|hu
    · exact (Uses.append_iff.mp hu).elim (fun z => .inr (common _ z (old v hv))) Or.inl
    exact .inr hu
  · rcases List.append_eq_cons_iff.mp e''.symm with ⟨rfl,rfl⟩ | ⟨w,rfl,rfl⟩
    · subst b
      rw [List.append_nil] at *
      left
      exact fun v hv hu => common _ hu ⟨a,List.mem_cons_self,hv⟩
    exact h l a w e'

theorem Guarded.running (h : Guarded T (fun _ => False) b) : Running b := by
  intro l a r e
  rcases h l a r e with root | ⟨c,hc,_,p⟩
  · cases l with
    | nil => exact .inl rfl
    | cons c l =>
      exact .inr ⟨c,List.mem_cons_self,fun v hv hu => False.elim (root _ hv hu)⟩
  exact .inr ⟨c,hc,fun v hv hu => p _ hv (.inl hu)⟩

/-- The first edge can replace the virtual root if it contains all public
    variables and carries the tag. -/
theorem Guarded.anchor (h : Guarded T P b) (first : ∃ a r, b = a :: r ∧
    T a.sym ∧ ∀ v, P v → a.At v) : Guarded T (fun _ => False) b := by
  obtain ⟨z,t,rfl,tag,hz⟩ := first
  intro l a r e
  rcases h l a r e with root | ⟨c,hc,tc,p⟩
  · rcases List.append_eq_cons_iff.mp e.symm with ⟨rfl,_⟩ | ⟨u,rfl,_⟩
    · left
      rintro v _ ⟨_,m,_⟩
      exact List.not_mem_nil m
    exact .inr ⟨z,List.mem_cons_self,fun _ => tag,
      fun v hv hu => hz _ (root _ hv (hu.resolve_right id))⟩
  exact .inr ⟨c,hc,tc,fun v hv hu => p _ hv (.inl (hu.resolve_right id))⟩

end Body

/-- Alpha-acyclicity via an ordering of atom occurrences with the
    running-intersection property. Duplicate atoms need not be removed. -/
def CQ.Alpha (q : CQ ar) : Prop := ∃ b : Body ar q.V, b.Perm q.body ∧ Body.Running b

theorem CQ.of_order {q : CQ ar} {T : R → Prop}
    (h : Body.Guarded T (fun _ => False) q.body) : q.Alpha :=
  ⟨q.body,List.Perm.refl _,h.running⟩

#print axioms Body.Guarded.append
#print axioms Body.Guarded.anchor
#print axioms CQ.of_order
end
end Bag.Raw
