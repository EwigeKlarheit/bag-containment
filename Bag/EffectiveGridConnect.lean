import Bag.EffectiveGridRegular
import Bag.EffectiveTripleLock

/- Every private variable lies in a component meeting a public name.
   The marker then joins all components, which also proves safety. -/
namespace Bag.Effective.Mesh.Grid
open Raw
open scoped Classical
noncomputable section

variable {V J I W : Type}

def Pinned (o : Open ar V) : Prop :=
  ∀ (x : V ⊕ o.Y → Bool) (s : Bool), (∀ i, x (.inl i) = s) →
    Triple.Agree o.body x → ∀ i, x (.inr i) = s

namespace Pinned
variable {o p : Open ar V} {u : Atom ar V}

theorem unit : Pinned (Open.unit ar V) := fun _ _ _ _ i => Empty.elim i

theorem lead (h : Pinned o) : Pinned (Grid.lead u o) :=
  fun x s hx hm => h x s hx (fun a ha => hm a (List.mem_cons_of_mem _ ha))

theorem single : Pinned (Grid.single u) := unit.lead

theorem join (h : Pinned o) (g : Pinned p) : Pinned (o.join p) := by
  intro x s hx hm i
  rcases (show o.Y ⊕ p.Y from i) with y|y
  · exact h (x ∘ Sum.map id (@Sum.inl o.Y p.Y)) s hx
      (fun a ha => hm _ (List.mem_append_left _ (List.mem_map_of_mem ha))) y
  · exact g (x ∘ Sum.map id (@Sum.inr o.Y p.Y)) s hx
      (fun a ha => hm _ (List.mem_append_right _ (List.mem_map_of_mem ha))) y

theorem power (h : Pinned o) (n : ℕ) : Pinned (o.power n) := by
  induction n with
  | zero => exact unit
  | succ _ ih => exact h.join ih

theorem each {f : J → Open ar V} (h : ∀ j, Pinned (f j)) (l : List J) :
    Pinned (Open.each f l) := by
  induction l with
  | nil => exact unit
  | cons i _ ih => exact (h i).join ih

theorem bind [Fintype J] {o : Open ar (V ⊕ J)} {u : Atom ar (V ⊕ J)}
    (h : Pinned o)
    (old : ∃ i v, u.args i = .inl v)
    (new : ∀ j, ∃ i, u.args i = .inr j) :
    Pinned (Grid.bind (Grid.lead u o)) := by
  intro x s hx hm
  let y : (V ⊕ J) ⊕ o.Y → Bool := x ∘ (Equiv.sumAssoc V J o.Y)
  have m : Triple.Agree (Grid.lead u o).body y := fun a ha => hm _ (List.mem_map_of_mem ha)
  obtain ⟨i,v,hi⟩ := old
  have hy : ∀ w, y (.inl w) = s := by
    rintro (a|j)
    · exact hx a
    obtain ⟨k,hk⟩ := new j
    have e : y (.inl (u.args k)) = y (.inl (u.args i)) := m _ List.mem_cons_self k i
    rw [hk,hi] at e
    exact e.trans (hx v)
  rintro (j|z)
  · exact hy (.inr j)
  · exact h.lead y s hy m z

end Pinned

variable (b : Plan I W) (idx : List I → ℕ)

theorem pin_row [Fintype W] (t : V) : Pinned (rRow b idx t) := by
  intro x s hx hm
  rintro (⟨⟩|w)
  · have ht : T (.inl t) (.inr (.inl ())) ∈ (rRow b idx t).body :=
      List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ List.mem_cons_self))
    exact (hm _ ht true false).trans (hx t)
  · have hw : M (.inr (.inl ())) (.inl t) (.inr (.inr w)) ∈ (rRow b idx t).body :=
      List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map_of_mem (b.names.all w))))
    exact (hm _ hw (2 : Fin 3) (1 : Fin 3)).trans (hx t)

local macro "hit_index" : tactic => `(tactic|
  first
  | exact ⟨first _,rfl⟩
  | exact ⟨middle _,rfl⟩
  | exact ⟨last _,rfl⟩)

local macro "pins" : tactic => `(tactic|
  repeat' (first
  | exact Pinned.unit
  | exact Pinned.single
  | apply Pinned.join
  | apply Pinned.power
  | (apply Pinned.each; intro l)
  | apply Pinned.bind
  | apply Pinned.lead
  | exact ⟨first _,_,rfl⟩
  | exact ⟨middle _,_,rfl⟩
  | (intro j; cases j <;> hit_index)))

theorem pin_diag (t : V) : Pinned (rDiag b t) := by
  unfold rDiag rPick
  pins

theorem pin_plus (t r : V) (l : List I) : Pinned (rPlus b idx t r l) := by
  unfold rPlus rP rPull
  pins

theorem pin_minus (t r : V) (l : List I) : Pinned (rMinus b idx t r l) := by
  unfold rMinus rChain rN rPush
  pins

theorem pin_right (t : V) : Pinned (rRight b idx t) := by
  unfold rRight rRoots rPick
  apply Pinned.bind
  · exact (((by pins : Pinned _).join (Pinned.each (pin_plus b idx _ _) _)).join
      (Pinned.each (pin_minus b idx _ _) _))
  · exact ⟨false,_,rfl⟩
  · rintro ⟨⟩; exact ⟨true,rfl⟩

theorem pin_lBranch [Fintype W] (t s c : V) : Pinned (lBranch b idx t s c) :=
  (((pin_diag b _).join Pinned.single).join Pinned.single).join ((pin_row b idx _).power _)

theorem pin_rBranch (t s c : V) : Pinned (rBranch b idx t s c) := by
  have sq : Pinned (rSquare c) := by unfold rSquare; pins
  exact (((pin_diag b _).join sq).join ((pin_diag b _).power _)).join (pin_right b idx _)

theorem Pinned.close {o : Open ar (Fin 3)} (h : Pinned o) :
    Triple.Connected (Grid.lead (mark 0 1 2) o).close.body := by
  refine ⟨⟨.inl 0⟩,?_⟩
  intro x hm
  have hx : ∀ i, x (.inl i) = x (.inl 0) := by
    intro i
    fin_cases i
    · rfl
    · exact hm _ List.mem_cons_self (1 : Fin 3) (0 : Fin 3)
    · exact hm _ List.mem_cons_self (2 : Fin 3) (0 : Fin 3)
  have all : ∀ i, x i = x (.inl 0) := by
    rintro (i|j)
    · exact hx _
    · exact h.lead x _ hx hm j
  exact fun i j => (all i).trans (all j).symm

theorem Pinned.safe {o : Open ar (Fin 3)} (h : Pinned o) :
    (Grid.lead (mark 0 1 2) o).close.Safe := by
  intro v
  by_contra hn
  let x : Fin 3 ⊕ o.Y → Bool := fun i => decide (i = v)
  have m : Triple.Agree (Grid.lead (mark 0 1 2) o).close.body x := by
    intro a ha i j
    have no (k) : a.args k ≠ v := fun e => hn ⟨a,ha,k,e⟩
    simp [x]
    exact iff_of_false (no i) (no j)
  have eq (i : Fin 3) : Sum.inl i = v := by
    have := h.close.2 x m (.inl i) v
    simpa [x] using this
  exact (show (0 : Fin 3) ≠ 1 by decide) (Sum.inl.inj ((eq 0).trans (eq 1).symm))

theorem connected_lhs [Fintype W] : Triple.Connected (lhs b idx).body := (pin_lBranch b idx _ _ _).close
theorem connected_rhs : Triple.Connected (rhs b idx).body := (pin_rBranch b idx _ _ _).close
theorem safe_lhs [Fintype W] : (lhs b idx).Safe := (pin_lBranch b idx _ _ _).safe
theorem safe_rhs : (rhs b idx).Safe := (pin_rBranch b idx _ _ _).safe

#print axioms connected_lhs
#print axioms connected_rhs
#print axioms safe_lhs
#print axioms safe_rhs
end
end Bag.Effective.Mesh.Grid
