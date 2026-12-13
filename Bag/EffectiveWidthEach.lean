import Bag.EffectiveWidthTree
namespace Bag.Raw.Width
open scoped Classical
noncomputable section
variable {L S V D Y W : Type} {b : S → Type}

theorem rename_rename (f : V → D) (g : D → W) (u : Atom b V) :
    (u.rename f).rename g = u.rename (g ∘ f) := rfl

theorem rename_inj {f : V → D} (h : Function.Injective f) :
    Function.Injective (Atom.rename (ar := b) f) := by
  rintro ⟨r,g⟩ ⟨s,h'⟩ e
  obtain ⟨rfl,q⟩ := Atom.mk.inj e
  have eq : g = h' := funext fun i => h (congrFun (eq_of_heq q) i)
  rw [eq]

variable (f : L → Open b V)

def point : (l : List L) → (i : Fin l.length) → (f (l.get i)).Y → (Open.each f l).Y
  | [], i => Fin.elim0 i
  | a :: l, i => Fin.cases (motive := fun j => (f ((a::l).get j)).Y →
       (Open.each f (a::l)).Y)
      Sum.inl (fun j => Sum.inr ∘ point l j) i

theorem point_inj (l : List L) (i : Fin l.length) : Function.Injective (point f l i) := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a l ih =>
    cases i using Fin.cases with
    | zero => exact Sum.inl_injective
    | succ j => exact Sum.inr_injective.comp (ih j)

theorem point_separate (l : List L) {i j : Fin l.length} (u : (f (l.get i)).Y) (v : (f (l.get j)).Y)
    (e : point f l i u = point f l j v) : i = j := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a l ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ t => cases e
    | succ s =>
      cases j using Fin.cases with
      | zero => cases e
      | succ t => exact congrArg Fin.succ (ih _ _ (Sum.inr.inj e))

theorem point_all (l : List L) (v : (Open.each f l).Y) :
    ∃ i u, point f l i u = v := by
  induction l with
  | nil => exact Empty.elim v
  | cons a l ih =>
    rcases v with u|u
    · exact ⟨0,u,rfl⟩
    · obtain ⟨i,x,rfl⟩ := ih u
      exact ⟨i.succ,x,rfl⟩

def put (l : List L) (i : Fin l.length) :=
  Sum.map (@id V) (point f l i)

theorem mem_each (l : List L) (u : Atom b (V ⊕ (Open.each f l).Y)) :
    u ∈ (Open.each f l).body ↔
    ∃ (i : Fin l.length) (v : Atom b (V ⊕ (f (l.get i)).Y)),
      v ∈ (f (l.get i)).body ∧ v.rename (put f l i) = u := by
  induction l with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨i,_⟩; exact Fin.elim0 i
  | cons a l ih =>
    change u ∈ ((f a).body.map (Atom.rename (Sum.map id Sum.inl)) ++
      (Open.each f l).body.map (Atom.rename (Sum.map id Sum.inr))) ↔ _
    constructor
    · intro h
      rcases (List.mem_append.mp h).imp List.mem_map.mp List.mem_map.mp with ⟨v,hv,rfl⟩|⟨w,hw,rfl⟩
      · exact ⟨0,v,hv,rfl⟩
      · obtain ⟨i,v,hv,rfl⟩ := (ih w).mp hw
        refine ⟨i.succ,v,hv,?_⟩
        have e : put f (a::l) i.succ = (Sum.map id Sum.inr) ∘ put f l i := by
          funext t; cases t <;> rfl
        rw [e]
        rfl
    · rintro ⟨i,v,hv,rfl⟩
      apply List.mem_append.mpr
      apply Or.imp List.mem_map.mpr List.mem_map.mpr
      cases i using Fin.cases with
      | zero => exact .inl ⟨v,hv,rfl⟩
      | succ i =>
        refine .inr ⟨_,(ih _).mpr ⟨i,v,hv,rfl⟩,?_⟩
        have e : put f (a::l) i.succ = (Sum.map id Sum.inr) ∘ put f l i := by
          funext t; cases t <;> rfl
        rw [e]
        rfl

theorem put_succ (a : L) (l : List L) (i : Fin l.length) :
    put f (a::l) i.succ = (Sum.map id Sum.inr) ∘ put f l i := by
  funext t; cases t <;> rfl

theorem put_unique (l : List L) (nd : (Open.each f l).body.Nodup) (i j : Fin l.length)
    (v : Atom b (V ⊕ (f (l.get i)).Y)) (u : Atom b (V ⊕ (f (l.get j)).Y))
    (hv : v ∈ (f (l.get i)).body) (hu : u ∈ (f (l.get j)).body)
    (eq : v.rename (put f l i) = u.rename (put f l j)) : i = j := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a l ih =>
    obtain ⟨_,ht,hne⟩ := List.nodup_append.mp nd
    have nt := List.Nodup.of_map _ ht
    have cross (v : Atom b (V ⊕ (f a).Y)) (hv : v ∈ (f a).body)
        (j : Fin l.length) (u : Atom b (V ⊕ (f (l.get j)).Y))
        (hu : u ∈ (f (l.get j)).body) :
        v.rename (put f (a::l) 0) ≠ u.rename (put f (a::l) j.succ) := by
      rw [put_succ]
      exact hne _ (List.mem_map_of_mem hv) _ (List.mem_map_of_mem
        ((mem_each f l _).mpr ⟨j,u,hu,rfl⟩))
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ t => exact False.elim (cross v hv t u hu eq)
    | succ s =>
      cases j using Fin.cases with
      | zero => exact False.elim (cross u hu s v hv eq.symm)
      | succ t =>
        rw [put_succ,put_succ] at eq
        apply congrArg Fin.succ
        apply ih nt s t v u hv hu
        exact rename_inj (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩) eq

#print axioms mem_each
#print axioms put_unique
end
end Bag.Raw.Width
