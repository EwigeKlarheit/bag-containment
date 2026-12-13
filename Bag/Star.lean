import Bag.Uniform
import Bag.Hash

namespace Bag
open Finset
noncomputable section
open scoped Classical

/-- An integer linear formula. Repeated entries carry their full coefficients.
    It says sum(negative terms) ≤ sum(positive terms). -/
structure Form (I : Type) where
  pos : List (Finset I)
  neg : List (Finset I)

namespace Form
variable {I D : Type} [Fintype I] [Fintype D]

def restrict (A : Finset I) (x : I → D) : (↥A → D) := fun i => x i.val

/-- A full relation and one projection relation per positive support.
    Symbols for unused supports may be omitted. -/
structure DB (I D : Type) where
  A : (I → D) → ℕ
  B : (S : Finset I) → (↥S → D) → ℕ

namespace DB
variable (d : DB I D)

def IsSet := (∀ x, d.A x ≤ 1) ∧ (∀ S x, d.B S x ≤ 1)

def degree (S : Finset I) (x : I → D) :=
  ∑ y : I → D, if restrict S y = restrict S x then d.A y else 0

def size (S : Finset I) := ∑ y : ↥S → D, d.B S y
end DB

variable (F : Form I)

def evalList {s : Sample} (x : I → s.Var) (L : List (Finset I)) :=
  (L.map (fun S => H (S.sup x))).sum

def Good {s : Sample} (x : I → s.Var) := evalList x F.neg ≤ evalList x F.pos
def Entropic := ∀ (s : Sample) (x : I → s.Var), F.Good x
def Uniform {s : Sample} (x : I → s.Var) := ∀ S : Finset I, (S.sup x).Flat

def copies := F.neg.length + 1

variable (d : DB I D)
def weight (x : I → D) := d.A x * (F.pos.map fun S => d.B S (restrict S x)).prod
def left := (∑ x : I → D, F.weight d x)^F.copies
def right := (∑ x : I → D, (F.weight d x)^F.copies *
    (F.neg.map fun S => d.degree S x).prod) * (F.pos.map d.size).prod

def Bag := ∀ (D : Type) [Fintype D] (d : DB I D), F.left d ≤ F.right d
def SetInput := ∀ (D : Type) [Fintype D] (d : DB I D), d.IsSet → F.left d ≤ F.right d

end Form
end
end Bag
