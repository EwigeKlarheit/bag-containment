import Bag.EffectiveJRead
import Bag.EffectiveShape

namespace Bag.Effective.J
open Raw Corridor
open scoped Classical
noncomputable section
variable {A B C : Type}

def Color (e : Edges A) (f : A → C) :=
  ∀ a ∈ e, f (a.args false) ≠ f (a.args true)

theorem extensions (f : B → Open binary A) (l : List B) (x : A → C) :
    (∃ y, Color (Open.each f l).body (Sum.elim x y)) ↔
      ∀ b ∈ l, ∃ y, Color (f b).body (Sum.elim x y) := by
  induction l with
  | nil => exact ⟨fun _ b h => (by cases h), fun _ => ⟨Empty.elim,fun _ h => by cases h⟩⟩
  | cons i l ih =>
    rw [List.forall_mem_cons,← ih]
    let g := Open.each f l
    constructor
    · rintro ⟨y,e⟩
      refine ⟨⟨y ∘ Sum.inl,?_⟩,⟨y ∘ Sum.inr,?_⟩⟩
      · intro u hu
        specialize e _ (List.mem_append_left _ (List.mem_map_of_mem (f:=Atom.rename _) hu))
        rw [show Sum.elim x (y ∘ Sum.inl) = Sum.elim x y ∘ Sum.map id Sum.inl by
          funext a; cases a <;> rfl]
        exact e
      · intro u hu
        specialize e _ (List.mem_append_right _ (List.mem_map_of_mem (f:=Atom.rename _) hu))
        rw [show Sum.elim x (y ∘ Sum.inr) = Sum.elim x y ∘ Sum.map id Sum.inr by
          funext a; cases a <;> rfl]
        exact e
    · rintro ⟨⟨y,hy⟩,⟨z,hz⟩⟩
      refine ⟨Sum.elim y z,?_⟩
      intro u hu
      rcases List.mem_append.mp hu with h|h
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
        specialize hy v hv
        rw [show Sum.elim x y = Sum.elim x (Sum.elim y z) ∘ Sum.map id Sum.inl by
          funext a; cases a <;> rfl] at hy
        exact hy
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
        specialize hz v hv
        rw [show Sum.elim x z = Sum.elim x (Sum.elim y z) ∘ Sum.map id Sum.inr by
          funext a; cases a <;> rfl] at hz
        exact hz

def piece (a : Arc A) := Gadget.wire block a.args

theorem extend4 (a : Arc A) :
    ∃ y, Color (piece a).body (Sum.elim (fun _ => (0 : Fin 4)) y) := by
  let y : Inside → Fin 4 := fun i => paint i.val
  let f : A ⊕ Inside → Fin 4 := Sum.elim (fun _ => 0) y
  have eq : ∀ i, f (Sum.map a.args id (ports i)) = paint i := by
    intro i
    by_cases hi : inner i
    · rw [show ports i = .inr ⟨i,hi⟩ from tab ⟨i,hi⟩]; rfl
    · simp [inner] at hi
      by_cases e : i = 0
      · subst i; rfl
      · rw [hi e]; rfl
  refine ⟨y,?_⟩
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  obtain ⟨⟨i,j⟩,h,rfl⟩ := List.mem_map.mp hv
  change f (Sum.map a.args id (ports i)) ≠ f (Sum.map a.args id (ports j))
  rw [eq,eq]
  exact four _ _ ((edges _ _).mpr (.inl h))

theorem fail3 (a : Arc A) (f : A ⊕ Inside → Fin 3)
    (e : Color (piece a).body f) : False := by
  let g := f ∘ Sum.map a.args id ∘ ports
  have h {i j} (p : (i,j) ∈ links) : g i ≠ g j :=
    e _ (List.mem_map_of_mem (List.mem_map_of_mem p))
  exact no_three g (fun i j m => ((edges _ _).mp m).elim h (fun p => (h p).symm))

abbrev decorate (q : CQ binary) := Gadget.expand indicator q

theorem fourable (q : CQ binary) : ∃ f : (decorate q).V → Fin 4, Color (decorate q).body f := by
  obtain ⟨y,hy⟩ := (extensions piece q.body (fun _ => (0 : Fin 4))).mpr (fun a _ => extend4 a)
  exact ⟨Sum.elim (fun _ => 0) y,hy⟩

theorem exact_four (q : CQ binary) (ne : q.body ≠ []) :
    ¬ ∃ f : (decorate q).V → Fin 3, Color (decorate q).body f := by
  rintro ⟨f,h⟩
  have eq : Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) = f := by funext i; cases i <;> rfl
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨y,hy⟩ := (extensions piece q.body (f ∘ Sum.inl)).mp
    ⟨f ∘ Sum.inr,by rw [← eq] at h; exact h⟩ a ha
  exact fail3 a _ hy

#print axioms fourable
#print axioms exact_four
end
end Bag.Effective.J
