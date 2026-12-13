import Bag.RawOrder

namespace Bag.Raw
open scoped Classical
noncomputable section

namespace Open
variable {R P Y Z : Type} {ar : R → Type} {q p : Open ar P} {T : R → Prop}

def Public : P ⊕ Y → Prop
  | .inl _ => True
  | .inr _ => False

def Ordered (T : R → Prop) (q : Open ar P) := Body.Guarded T Public q.body

/-- A first atom containing all shared variables. -/
def Head (T : R → Prop) (q : Open ar P) :=
  ∃ a r, q.body = a :: r ∧ T a.sym ∧ ∀ i : P, a.At (.inl i)

theorem Head.join (h : Head T q) (p : Open ar P) : Head T (q.join p) := by
  obtain ⟨a,r,e,t,k⟩ := h
  unfold Head Open.join
  dsimp only
  rw [e,List.map_cons,List.cons_append]
  exact ⟨_,_,rfl,t,fun i => (k i).rename (Sum.map id (@Sum.inl q.Y p.Y))⟩

theorem Head.power (h : Head T q) (n : ℕ) : Head T (q.power (n+1)) := h.join _

theorem Ordered.closed [Fintype P] (h : Ordered T q) (t : Head T q) :
    Body.Guarded T (fun _ => False) q.close.body := by
  obtain ⟨a,r,e,k,p⟩ := t
  apply Body.Guarded.anchor h
  refine ⟨a,r,e,k,?_⟩
  rintro (i|y) hv
  · exact p i
  · exact False.elim hv

theorem Ordered.empty {q : Open ar Empty} (h : Ordered T q) :
    Body.Guarded T (fun _ => False) q.close.body := by
  have f : (Public : Empty ⊕ q.Y → Prop) = (fun _ => False) := by
    funext v
    cases v with
    | inl i => exact Empty.elim i
    | inr y => rfl
  unfold Ordered at h
  rw [f] at h
  exact h

theorem Ordered.join (h : Ordered T q) (k : Ordered T p) : Ordered T (q.join p) := by
  let f : P ⊕ q.Y → P ⊕ (q.Y ⊕ p.Y) := Sum.map id Sum.inl
  let g : P ⊕ p.Y → P ⊕ (q.Y ⊕ p.Y) := Sum.map id Sum.inr
  have a : Body.Guarded T Public (q.body.map (Atom.rename f)) :=
    Body.Guarded.rename h f (Function.injective_id.sumMap Sum.inl_injective)
      (fun v => by cases v <;> exact Iff.rfl)
  have b : Body.Guarded T Public (p.body.map (Atom.rename g)) :=
    Body.Guarded.rename k g (Function.injective_id.sumMap Sum.inr_injective)
      (fun v => by cases v <;> exact Iff.rfl)
  apply a.append b
  rintro v ⟨x,hx,i,rfl⟩ ⟨y,hy,j,e⟩
  obtain ⟨x',_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨y',_,rfl⟩ := List.mem_map.mp hy
  change g (y'.args j) = f (x'.args i) at e
  change Public (f (x'.args i))
  cases h : x'.args i with
  | inl => trivial
  | inr =>
    rw [h] at e
    cases z : y'.args j <;> rw [z] at e <;> cases e

theorem Ordered.power (h : Ordered T q) (n : ℕ) : Ordered T (q.power n) := by
  induction n with
  | zero => exact Body.Guarded.nil
  | succ n ih => exact h.join ih

theorem ordered_each {J : Type} (f : J → Open ar P) (L : List J)
    (h : ∀ i, Ordered T (f i)) : Ordered T (each f L) := by
  induction L with
  | nil => exact Body.Guarded.nil
  | cons i _ ih => exact (h i).join ih

theorem ordered_fresh {s : CQ ar} (h : Body.Guarded T (fun _ => False) s.body) :
    Ordered T (fresh P s) :=
  h.rename Sum.inr Sum.inr_injective (fun _ => Iff.rfl)

theorem ordered_fixed (s : CQ ar) : Ordered T (fixed s) := by
  intro l a r _
  left
  rintro (i|j) _ _
  · trivial
  · exact Empty.elim j
end Open

variable {I : Type} [Fintype I] (F : Form I)

/-- The full atom is first and contains every variable. -/
theorem order_base : Body.Guarded (fun r => r = none) (fun _ => False) (base F).body := by
  have h : Body.Guarded (fun r => r = none) (fun _ => True) (center F) :=
    fun _ _ _ _ => .inl (fun _ _ _ => trivial)
  exact h.anchor ⟨full,_,rfl,rfl,fun i _ => ⟨i,rfl⟩⟩

theorem order_left : Body.Guarded (fun r => r = none) (fun _ => False) (left F).body :=
  ((Open.ordered_fresh (P:=Empty) (order_base F)).power F.copies).empty

theorem order_right : Body.Guarded (fun r => r = none) (fun _ => False) (right F).body := by
  let T : R I → Prop := fun r => r = none
  have a : Open.Ordered T (anchor F) := Open.ordered_fixed (base F)
  have z : Open.Head T (anchor F) := by
    exact ⟨full.rename Sum.inl,(F.pos.map part).map (Atom.rename Sum.inl),
      rfl,rfl,fun i => ⟨i,rfl⟩⟩
  have b : Open.Ordered T (arms F) :=
    Open.ordered_each _ F.neg (fun _ => Body.Guarded.single)
  have c : Open.Ordered T (extras F) :=
    Open.ordered_each _ F.pos (fun S => Open.ordered_fresh (s:=singleB S) Body.Guarded.single)
  exact (((a.power F.copies).join b).join c).closed (((z.power F.neg.length).join _).join _)

theorem alpha_left : (left F).Alpha := CQ.of_order (order_left F)
theorem alpha_right : (right F).Alpha := CQ.of_order (order_right F)

#print axioms alpha_left
#print axioms alpha_right
end
end Bag.Raw
