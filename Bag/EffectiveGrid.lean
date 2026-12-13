import Bag.EffectiveMesh

/- The vocabulary does not grow with the input. In a slice, the two
   support symbols encode a list's index by a multiplicity, not a test
   on a domain element. -/
namespace Bag.Effective.Mesh.Grid
open Raw
open scoped Classical
noncomputable section

inductive Sym
  | T | M | B | G | K | L | P0 | P1 | N0 | N1 | mark | factor
  deriving DecidableEq, Fintype

def ar : Sym → Type
  | .M | .K | .L | .mark => Fin 3
  | _ => Bool

instance (s : Sym) : Fintype (ar s) := by
  cases s <;> simp only [ar] <;> infer_instance

variable {I W D : Type}

def pair (u v : D) (b : Bool) := if b then v else u

def tri (u v w : D) : Fin 3 → D
  | 0 => u
  | 1 => v
  | 2 => w

theorem map_pair {V : Type} (f : D → V) (u v : D) :
    f ∘ pair u v = pair (f u) (f v) := by
  funext b; cases b <;> rfl

theorem map_tri {V : Type} (f : D → V) (u v w : D) :
    f ∘ tri u v w = tri (f u) (f v) (f w) := by
  funext j; fin_cases j <;> rfl

def slice (idx : List I → ℕ) (d : Input ar D) (t : D) : Mesh.DB I D where
  T := fun r => d .T (pair t r)
  M := fun r z => d .M (tri r t z)
  B := fun x => d .B (pair t x)
  G := fun z x => d .G (pair z x)
  K := fun r a b => d .K (tri r a b)
  L := fun a b z => d .L (tri a b z)
  P := fun l z => d .P0 (pair t z) ^ (2 * idx l) * d .P1 (pair t z)
  N := fun l r z => d .N0 (pair r z) ^ (2 * idx l) * d .N1 (pair r z)

variable (b : Plan I W) (idx : List I → ℕ) [Fintype D] (d : Input ar D)

def q [Fintype W] := ∑ t, ∑ s, ∑ c,
  d .mark (tri t s c) * diagonal b (slice idx d s) *
    d .factor (pair c t) * d .factor (pair c s) * left b (slice idx d t)

def p := ∑ t, ∑ s, ∑ c,
  d .mark (tri t s c) * diagonal b (slice idx d s) *
    (∑ v, d .factor (pair c v) ^ 2) * diagonal b (slice idx d s) ^ b.copies *
    right b (slice idx d t)

#print axioms map_tri
end
end Bag.Effective.Mesh.Grid
