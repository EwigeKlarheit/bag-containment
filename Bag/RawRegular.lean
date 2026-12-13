import Bag.MarkedRaw

/- The query pairs allow duplicate atoms. Each individual atom, however,
   uses a different variable in each of its argument positions. -/
namespace Bag.Raw
noncomputable section
variable {R V W P : Type} {ar : R → Type}

def Body.Regular (b : Body ar V) := ∀ a ∈ b, Function.Injective a.args
def CQ.Regular (q : CQ ar) := Body.Regular q.body
def Open.Regular (q : Open ar P) := Body.Regular q.body

theorem Body.Regular.rename {b : Body ar V} (h : Body.Regular b) {f : V → W}
    (inj : Function.Injective f) : Body.Regular (b.map (Atom.rename f)) := by
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  exact inj.comp (h z hz)

namespace Open
variable {q p : Open ar P}

theorem Regular.join (h : q.Regular) (k : p.Regular) : (q.join p).Regular := by
  intro a ha
  rcases List.mem_append.mp ha with hl|hr
  · exact Body.Regular.rename h (Function.injective_id.sumMap Sum.inl_injective) a hl
  · exact Body.Regular.rename k (Function.injective_id.sumMap Sum.inr_injective) a hr

theorem regular_unit : (unit ar P).Regular := fun _ h => False.elim (List.not_mem_nil h)

theorem Regular.power (h : q.Regular) (n : ℕ) : (q.power n).Regular := by
  induction n with
  | zero => exact regular_unit
  | succ n ih => exact h.join ih

theorem regular_each {J : Type} (f : J → Open ar P) (L : List J) (h : ∀ i, (f i).Regular) :
    (each f L).Regular := by
  induction L with
  | nil => exact regular_unit
  | cons i L ih => exact (h i).join ih

theorem regular_fresh {s : CQ ar} (h : s.Regular) : (fresh P s).Regular :=
  Body.Regular.rename h Sum.inr_injective

theorem regular_fixed {s : CQ ar} (h : s.Regular) : (fixed s).Regular :=
  Body.Regular.rename h Sum.inl_injective

end Open
variable {I : Type} (F : Form I)

theorem regular_singleB (S : Finset I) : (singleB S).Regular := by
  intro a ha
  have eq : a = ⟨some S,id⟩ := List.mem_singleton.mp ha
  subst a
  exact Function.injective_id

theorem wire_inj (S : Finset I) : Function.Injective (wire S) := by
  have left : Function.LeftInverse (Sum.elim id Subtype.val) (wire S) := by
    intro i
    unfold wire
    split <;> rfl
  exact left.injective

variable [Fintype I]

theorem regular_singleA (S : Finset I) : (singleA S).Regular := by
  intro a ha
  have eq : a = ⟨none,wire S⟩ := List.mem_singleton.mp ha
  subst a
  exact wire_inj _

theorem regular_base : (base F).Regular := by
  intro a ha
  change a ∈ full :: F.pos.map part at ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact Function.injective_id
  obtain ⟨S,_,rfl⟩ := List.mem_map.mp ha
  exact Subtype.val_injective

theorem regular_left : (left F).Regular :=
  (Open.regular_fresh (P:=Empty) (regular_base F)).power F.copies

theorem regular_right : (right F).Regular := by
  have a : (anchor F).Regular := Open.regular_fixed (regular_base F)
  have b : (arms F).Regular := Open.regular_each _ F.neg regular_singleA
  have c : (extras F).Regular :=
    Open.regular_each _ F.pos (fun S => Open.regular_fresh (regular_singleB S))
  exact ((a.power F.copies).join b).join c

namespace Marked

omit [Fintype I] in
theorem tag_inj {a : Atom (Raw.ar (I:=I)) V} (h : Function.Injective a.args) :
    Function.Injective (tagAtom a).args := by
  rcases a with ⟨(_|S),f⟩
  · change Function.Injective (Sum.elim (fun _ : Unit => Sum.inl (α:=Bool) false)
      (fun i : I => Sum.inr (f i)))
    rintro (j|i) (k|l) e
    · exact congrArg Sum.inl (Subsingleton.elim j k)
    · cases e
    · cases e
    · exact congrArg Sum.inr (h (Sum.inr.inj e))
  · exact Sum.inr_injective.comp h

omit [Fintype I] in
theorem regular_tagged {q : CQ (Raw.ar (I:=I))} (h : q.Regular) : (tagged q).Regular := by
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  exact tag_inj (h z hz)

omit [Fintype I] in
theorem regular_link : (link (I:=I)).Regular := by
  intro a ha
  have eq : a = ⟨.inl false,Sum.inl⟩ := List.mem_singleton.mp ha
  subst a
  exact Sum.inl_injective

omit [Fintype I] in
theorem regular_unary : (unary (I:=I)).Regular := by
  intro a ha
  change a ∈ ([⟨.inl true,fun _ => Sum.inl false⟩,⟨.inl true,fun _ => Sum.inl true⟩] :
    Body (ar (I:=I)) (Bool ⊕ Empty)) at ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact fun _ _ _ => Subsingleton.elim (α:=Unit) _ _
  have e := List.mem_singleton.mp ha
  subst a
  exact fun _ _ _ => Subsingleton.elim (α:=Unit) _ _

omit [Fintype I] in
theorem regular_square : (square (I:=I)).Regular := by
  intro a ha
  change a ∈ ([⟨.inl true,Sum.inr⟩,⟨.inl true,Sum.inr⟩] :
    Body (ar (I:=I)) (Bool ⊕ Unit)) at ha
  have e := (List.mem_cons.mp ha).elim id (fun h => List.mem_singleton.mp h)
  subst a
  exact Sum.inr_injective

theorem regular_extra : (extra (I:=I)).Regular := by
  intro a ha
  have eq : a = ⟨.inr none,Sum.elim (fun _ => Sum.inl true) Sum.inr⟩ :=
    List.mem_singleton.mp ha
  subst a
  change Function.Injective (Sum.elim (fun _ : Unit => Sum.inl true) (@Sum.inr Bool I))
  rintro (j|i) (k|l) e
  · exact congrArg Sum.inl (Subsingleton.elim j k)
  · cases e
  · cases e
  · exact congrArg Sum.inr (Sum.inr.inj e)

theorem regular_left : (left F).Regular :=
  ((regular_link.join regular_extra).join regular_unary).join
    (regular_tagged (Raw.regular_left F))

theorem regular_right : (right F).Regular :=
  (((regular_link.join regular_extra).join regular_square).join (regular_extra.power F.copies)).join
    (regular_tagged (Raw.regular_right F))
end Marked

#print axioms regular_left
#print axioms regular_right
#print axioms Marked.regular_left
#print axioms Marked.regular_right
end
end Bag.Raw
