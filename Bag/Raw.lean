import Bag.Star

/- Pure Boolean CQs. A relation has a finite type of argument positions.
   A body is a list, so repeated occurrences contribute repeated factors.
   The count sums over all assignments, even those identifying variables. -/
namespace Bag.Raw
open Finset
open scoped Classical
noncomputable section

variable {R V W P D : Type} {ar : R → Type}

abbrev Input {R : Type} (ar : R → Type) (D : Type) :=
  (r : R) → (ar r → D) → ℕ

def IsSet (d : Input ar D) := ∀ r a, d r a ≤ 1

structure Atom {R : Type} (ar : R → Type) (V : Type) where
  sym : R
  args : ar sym → V

def Atom.rename (f : V → W) (a : Atom ar V) : Atom ar W := ⟨a.sym, f ∘ a.args⟩

abbrev Body {R : Type} (ar : R → Type) (V : Type) := List (Atom ar V)

namespace Body

def wt (b : Body ar V) (d : Input ar D) (x : V → D) : ℕ :=
  (b.map fun a => d a.sym (x ∘ a.args)).prod

theorem wt_append (b c : Body ar V) (d : Input ar D) (x : V → D) :
    wt (b ++ c) d x = wt b d x * wt c d x := by
  rw [wt,List.map_append,List.prod_append]; rfl

theorem wt_rename (b : Body ar V) (d : Input ar D) (f : V → W) (x : W → D) :
    wt (b.map (Atom.rename f)) d x = wt b d (x ∘ f) := by
  rw [wt,List.map_map]; rfl

def Uses (b : Body ar V) (v : V) : Prop :=
  ∃ a ∈ b, ∃ i : ar a.sym, a.args i = v

def Positive (b : Body ar V) : Prop := ∀ a ∈ b, Nonempty (ar a.sym)

theorem Uses.rename {b : Body ar V} {v : V} (h : Uses b v) (f : V → W) :
    Uses (b.map (Atom.rename f)) (f v) := by
  obtain ⟨a,ha,i,rfl⟩ := h
  exact ⟨_,List.mem_map_of_mem ha,i,rfl⟩

theorem Uses.left {b : Body ar V} {v : V} (h : Uses b v) (c : Body ar V) :
    Uses (b ++ c) v := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,List.mem_append_left _ ha,h⟩

theorem Uses.right {b : Body ar V} {v : V} (h : Uses b v) (c : Body ar V) :
    Uses (c ++ b) v := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,List.mem_append_right _ ha,h⟩

theorem Positive.rename {b : Body ar V} (h : Positive b) (f : V → W) :
    Positive (b.map (Atom.rename f)) := by
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  exact h z hz

theorem Positive.append {b c : Body ar V} (h : Positive b) (k : Positive c) :
    Positive (b ++ c) :=
  fun a ha => (List.mem_append.mp ha).elim (h a) (k a)

end Body

structure CQ {R : Type} (ar : R → Type) where
  V : Type
  [finite : Fintype V]
  body : Body ar V

attribute [instance] CQ.finite

namespace CQ

def eval (q : CQ ar) [Fintype D] (d : Input ar D) := ∑ x : q.V → D, Body.wt q.body d x

def Safe (q : CQ ar) := ∀ v, Body.Uses q.body v
def Positive (q : CQ ar) := Body.Positive q.body

def Bag (q p : CQ ar) :=
  ∀ (D : Type) [Fintype D] (d : Input ar D), q.eval d ≤ p.eval d

def SetInput (q p : CQ ar) :=
  ∀ (D : Type) [Fintype D] (d : Input ar D), IsSet d → q.eval d ≤ p.eval d

end CQ

/-- A construction aid. Names in P are shared. Names in Y are private to
    the fragment. Closing a fragment just keeps the same list of atoms. -/
structure Open {R : Type} (ar : R → Type) (P : Type) where
  Y : Type
  [finite : Fintype Y]
  body : Body ar (P ⊕ Y)

attribute [instance] Open.finite

namespace Open

def eval (q : Open ar P) [Fintype D] (d : Input ar D) (x : P → D) :=
  ∑ y : q.Y → D, Body.wt q.body d (Sum.elim x y)

def close [Fintype P] (q : Open ar P) : CQ ar where
  V := P ⊕ q.Y
  body := q.body

def unit (ar : R → Type) (P : Type) : Open ar P where
  Y := Empty
  body := []

def join (q p : Open ar P) : Open ar P where
  Y := q.Y ⊕ p.Y
  body := q.body.map (Atom.rename (Sum.map id Sum.inl)) ++
    p.body.map (Atom.rename (Sum.map id Sum.inr))

def power (q : Open ar P) : ℕ → Open ar P
  | 0 => unit ar P
  | n+1 => join q (power q n)

def each {J : Type} (f : J → Open ar P) : List J → Open ar P
  | [] => unit ar P
  | i :: is => join (f i) (each f is)

def fresh (P : Type) (q : CQ ar) : Open ar P where
  Y := q.V
  body := q.body.map (Atom.rename Sum.inr)

def fixed (q : CQ ar) : Open ar q.V where
  Y := Empty
  body := q.body.map (Atom.rename Sum.inl)

variable [Fintype D] (d : Input ar D) (x : P → D)

theorem eval_close [Fintype P] (q : Open ar P) :
    q.close.eval d = ∑ x : P → D, q.eval d x := by
  let g := fun z : (P → D) × (q.Y → D) => Body.wt q.body d (Sum.elim z.1 z.2)
  rw [show (∑ x : P → D, q.eval d x) = ∑ z, g z from (Fintype.sum_prod_type g).symm]
  let e : (q.close.V → D) ≃ (P → D) × (q.Y → D) := Equiv.sumArrowEquivProdArrow P q.Y D
  refine Fintype.sum_equiv e (Body.wt q.close.body d) g (fun x => ?_)
  change Body.wt q.body d x = Body.wt q.body d (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr))
  congr 1
  funext v
  cases v <;> rfl

theorem eval_unit : (unit ar P).eval d x = 1 := by
  letI : IsEmpty (unit ar P).Y := inferInstanceAs (IsEmpty Empty)
  rw [eval,Fintype.sum_unique]; rfl

theorem eval_join (q p : Open ar P) :
    (join q p).eval d x = q.eval d x * p.eval d x := by
  let g := fun z : (q.Y → D) × (p.Y → D) =>
    Body.wt q.body d (Sum.elim x z.1) * Body.wt p.body d (Sum.elim x z.2)
  calc
    _ = ∑ z, g z := by
      let e : ((join q p).Y → D) ≃ (q.Y → D) × (p.Y → D) :=
        Equiv.sumArrowEquivProdArrow q.Y p.Y D
      refine Fintype.sum_equiv e (fun y => Body.wt (join q p).body d (Sum.elim x y)) g
        (fun y => ?_)
      unfold join
      dsimp only
      rw [Body.wt_append,Body.wt_rename,Body.wt_rename,Sum.elim_comp_map,Sum.elim_comp_map]
      rfl
    _ = _ := by rw [Fintype.sum_prod_type,eval,eval,sum_mul]; simp only [g,mul_sum]

theorem eval_power (q : Open ar P) (n : ℕ) :
    (q.power n).eval d x = q.eval d x ^ n := by
  induction n with
  | zero => rw [power,eval_unit,pow_zero]
  | succ n ih => rw [power,eval_join,ih,pow_succ']

theorem eval_each {J : Type} (f : J → Open ar P) (L : List J) :
    (each f L).eval d x = (L.map (fun j => (f j).eval d x)).prod := by
  induction L with
  | nil => rw [each,eval_unit]; rfl
  | cons i L ih => rw [each,eval_join,ih]; rfl

theorem eval_fresh (q : CQ ar) : (fresh P q).eval d x = q.eval d := by
  exact sum_congr rfl (fun y _ => Body.wt_rename _ _ _ _)

theorem eval_fixed (q : CQ ar) (a : q.V → D) :
    (fixed q).eval d a = Body.wt q.body d a := by
  letI : IsEmpty (fixed q).Y := inferInstanceAs (IsEmpty Empty)
  rw [eval,Fintype.sum_unique]
  exact Body.wt_rename _ _ _ _

#print axioms eval_close
#print axioms eval_join
end Open
end
end Bag.Raw
