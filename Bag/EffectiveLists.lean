import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Halting
import Mathlib.Data.Finset.Card

/- Column names are pairs of naturals, within the two inclusive bounds.
   A support is an explicit list of column names interpreted as a set. -/
namespace Bag.Effective
noncomputable section

abbrev Index := ℕ × ℕ
abbrev Support := List Index
abbrev Terms := List Support
abbrev Sides := Terms × Terms
abbrev Row := List (Option Support)
abbrev Rows := List Row
abbrev Syntax := Index × Rows × Rows × Terms × Terms

/-- Left: a fresh tuple for each row. Right: the same tuple for every
    central row, then one fresh A-atom per attachment (agreeing on its
    listed columns), then one wholly fresh B-atom per projection. Each row
    lists all its atoms: none denotes A and some S denotes B_S. -/
def emit (dim : Index) (w : Sides) : Syntax :=
  let r : Row := none :: w.1.map some
  let c := List.replicate (w.2.length + 1) r
  (dim,c,c,w.2,w.1)

theorem pr_copy {α β : Type} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {f : α → β} (hn : Primrec n) (hf : Primrec f) :
    Primrec (fun x => List.replicate (n x) (f x)) := by
  have h : Primrec (fun x => (List.range (n x)).map fun _ => f x) :=
    Primrec.list_map (Primrec.list_range.comp hn) (hf.comp Primrec.fst).to₂
  exact h.of_eq fun x => by rw [List.map_const', List.length_range]

theorem pr_emit : Primrec₂ emit := by
  let a : Index × Sides → Row := fun p => none :: p.2.1.map some
  have ha : Primrec a := Primrec.list_cons.comp (Primrec.const none)
    (Primrec.list_map (Primrec.fst.comp Primrec.snd) (Primrec.option_some.comp Primrec.snd).to₂)
  have h := pr_copy (n:=fun p : Index × Sides => p.2.2.length+1)
    (Primrec.succ.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))) ha
  exact .mk (Primrec.fst.pair (h.pair (h.pair ((Primrec.snd.comp Primrec.snd).pair
    (Primrec.fst.comp Primrec.snd)))))

def plus (a b : Sides) : Sides := (a.1 ++ b.1,a.2 ++ b.2)
def swap (a : Sides) : Sides := (a.2,a.1)
def total (n : ℕ) (f : ℕ → Sides) : Sides :=
  ((List.range n).flatMap fun i => (f i).1, (List.range n).flatMap fun i => (f i).2)
def scale (k : ℕ) (a : Sides) : Sides :=
  ((List.replicate k a.1).flatten,(List.replicate k a.2).flatten)

theorem pr_plus : Primrec₂ plus := .mk <|
  (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem pr_swap : Primrec swap := Primrec.snd.pair Primrec.fst

theorem pr_total {f : ℕ → Sides} (hf : Primrec f) : Primrec (fun n => total n f) :=
  (Primrec.list_flatMap Primrec.list_range ((Primrec.fst.comp hf).comp Primrec.snd).to₂).pair
    (Primrec.list_flatMap Primrec.list_range ((Primrec.snd.comp hf).comp Primrec.snd).to₂)

theorem pr_scale (k : ℕ) : Primrec (scale k) :=
  (Primrec.list_flatten.comp (pr_copy (Primrec.const k) Primrec.fst)).pair
    (Primrec.list_flatten.comp (pr_copy (Primrec.const k) Primrec.snd))

theorem pr_fixed {α β : Type} [Primcodable β] (l : List α) (f : ℕ → α → β)
    (h : ∀ a, Primrec (fun n => f n a)) :
    Primrec (fun n => l.map (f n)) := by
  induction l with
  | nil => exact Primrec.const []
  | cons i l ih => exact Primrec.list_cons.comp (h i) ih

theorem pr_two : Primrec (fun n : ℕ => (2:ℕ)^n) := by
  have h : Primrec (fun n : ℕ => Nat.rec (motive:=fun _ => ℕ) 1 (fun _ m => m*2) n) :=
    Primrec.nat_rec₁ 1 (.mk (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)))
  exact h.of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (·*2) ih

#print axioms pr_emit
#print axioms pr_total
#print axioms pr_two
end
end Bag.Effective

