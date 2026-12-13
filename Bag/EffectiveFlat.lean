import Bag.EffectiveDomain

/- Flat atom-list format. Symbols are numbers, with arity implicit in
   argument length. Variables and constants have disjoint namespaces.
   Names in the binder list are distinct, all variables declared, and the
   two heads have equal length on well-formed inputs. A common c declares
   the constants 0,...,c-1. The enumeration test is total even off that
   promise. A database is a finite association list, absent rows weigh 0.
   For set input each entry is capped at 1. Domain size ranges over c+n. -/
namespace Bag.Effective.Flat
open FiniteSearch
noncomputable section

abbrev Term := ℕ ⊕ ℕ
abbrev Atom (V : Type) := ℕ × List V
abbrev Body (V : Type) := List (Atom V)
abbrev Code := List ℕ × List Term × Body Term
abbrev Pair := ℕ × Code × Code
abbrev DB := Table (Atom ℕ)
abbrev Trial := ℕ × List ℕ × DB
abbrev Env := Table ℕ

def value (x : Env) (t : Term) : ℕ := Sum.casesOn t (look x) id
def row (x : Env) (a : Atom Term) : Atom ℕ := (a.1,a.2.map (value x))

def read (sets : Bool) (d : DB) (a : Atom ℕ) :=
  if sets then min (look d a) 1 else look d a

def body (sets : Bool) (d : DB) (b : Body Term) (x : Env) :=
  (b.map fun a => read sets d (row x a)).prod

def point (sets : Bool) (q : Code) (w : Trial) (x : Env) :=
  if q.2.1.map (value x) = w.2.1 then body sets w.2.2 q.2.2 x else 0

def count (sets : Bool) (c : ℕ) (q : Code) (w : Trial) :=
  ((enums q.1 (c+w.1)).map (point sets q w)).sum

def Included (sets : Bool) (p : Pair) : Prop :=
  ∀ w : Trial, count sets p.1 p.2.1 w ≤ count sets p.1 p.2.2 w

theorem pr_value : Primrec₂ value :=
  .mk (Primrec.sumCasesOn Primrec.snd
    (pr_look.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂ Primrec.snd.to₂)

theorem pr_row : Primrec₂ row :=
  .mk ((Primrec.fst.comp Primrec.snd).pair (Primrec.list_map (Primrec.snd.comp Primrec.snd)
    (pr_value.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂))

variable (sets : Bool)
theorem pr_read : Primrec₂ (read sets) := by
  cases sets
  · exact pr_look
  · exact .mk <| Primrec.nat_min.comp (pr_look.comp Primrec.fst Primrec.snd) (Primrec.const 1)

theorem pr_body : Primrec (fun z : DB × Body Term × Env => body sets z.1 z.2.1 z.2.2) :=
  pr_prod.comp <| Primrec.list_map (Primrec.fst.comp Primrec.snd)
    ((pr_read sets).comp (Primrec.fst.comp Primrec.fst)
      (pr_row.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)).to₂

theorem pr_point : Primrec (fun z : Code × Trial × Env => point sets z.1 z.2.1 z.2.2) := by
  have q : Primrec (fun z : Code × Trial × Env => z.1) := Primrec.fst
  have w : Primrec (fun z : Code × Trial × Env => z.2.1) := Primrec.fst.comp Primrec.snd
  have x : Primrec (fun z : Code × Trial × Env => z.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.ite (Primrec.eq.comp (Primrec.list_map (Primrec.fst.comp (Primrec.snd.comp q))
    (pr_value.comp (x.comp Primrec.fst) Primrec.snd).to₂)
      (Primrec.fst.comp (Primrec.snd.comp w)))
    ((pr_body sets).comp ((Primrec.snd.comp (Primrec.snd.comp w)).pair
      ((Primrec.snd.comp (Primrec.snd.comp q)).pair x))) (Primrec.const 0)

theorem pr_count : Primrec (fun z : ℕ × Code × Trial => count sets z.1 z.2.1 z.2.2) := by
  have q : Primrec (fun z : ℕ × Code × Trial => z.2.1) := Primrec.fst.comp Primrec.snd
  have w : Primrec (fun z : ℕ × Code × Trial => z.2.2) := Primrec.snd.comp Primrec.snd
  exact pr_sum.comp <| Primrec.list_map
    (pr_enums.comp (Primrec.fst.comp q) (Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp w)))
    ((pr_point sets).comp ((q.comp Primrec.fst).pair ((w.comp Primrec.fst).pair Primrec.snd))).to₂

private theorem counter {A B : Type} [Primcodable A] [Primcodable B]
    {l r : A → B → ℕ}
    (hl : Primrec (fun x : A × B => l x.1 x.2))
    (hr : Primrec (fun x : A × B => r x.1 x.2)) :
    REPred (fun x => ¬ ∀ y, l x y ≤ r x y) := by
  have t : PrimrecRel (fun p => fun w => r p w < l p w) := Primrec.nat_lt.comp hr hl
  exact (exists_re t).of_eq (fun x => by simp only [not_forall,not_le])

private theorem paired {A B : Type} [Primcodable A] [Primcodable B]
    (d : ℕ → A → B → ℕ) (hd : Primrec (fun z : ℕ × A × B => d z.1 z.2.1 z.2.2)) :
    REPred (fun p : ℕ × A × A => ¬ ∀ w, d p.1 p.2.1 w ≤ d p.1 p.2.2 w) := by
  apply counter (l:=fun p : ℕ × A × A => d p.1 p.2.1)
    (r:=fun p : ℕ × A × A => d p.1 p.2.2)
  · exact hd.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))
  · exact hd.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))

theorem counter_RE : REPred (fun p : Pair => ¬Included sets p) :=
  paired (count sets) (pr_count sets)

#print axioms pr_count
#print axioms counter_RE
end
end Bag.Effective.Flat
