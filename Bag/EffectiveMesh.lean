import Bag.EffectiveBridge
import Bag.EffectiveHeight

/- A signed list with a redundant description of joint values. Roles in
   W are syntactic variables, not constraints on the input data. -/
namespace Bag.Effective.Mesh
open Raw
open scoped Classical
noncomputable section

structure Plan (I W : Type) where
  pos : List (List I)
  neg : List (List I)
  atom : I → W
  node : List I → W
  names : Flat.Names W

variable {I W D : Type}

namespace Plan
variable (b : Plan I W)

def form : Form I := ⟨b.pos.map List.toFinset, b.neg.map List.toFinset⟩
def copies := b.neg.length + 1

theorem two {l : List I} (h : l ∈ b.neg) : 2 ≤ b.copies := by
  have := List.length_pos_of_mem h; unfold copies; omega

theorem one : 1 ≤ b.copies := Nat.succ_pos _
end Plan

/- All functions in a local slice have natural weights; tag arguments
   are fixed until the final summation. -/
structure DB (I D : Type) where
  T : D → ℕ
  M : D → D → ℕ
  B : D → ℕ
  G : D → D → ℕ
  K : D → D → D → ℕ
  L : D → D → D → ℕ
  P : List I → D → ℕ
  N : List I → D → D → ℕ

variable (b : Plan I W) (d : DB I D)
abbrev Assign (W D : Type) := D × (W → D)

def leaf (u : Assign W D) (l : List I) :=
  d.P l (u.2 (b.node l)) * (l.map (fun i => d.G (u.2 (b.node l)) (u.2 (b.atom i)))).prod

def tree (u : Assign W D) : List I → ℕ
  | [] => d.B (u.2 (b.node []))
  | i :: l =>
    (d.K u.1 (u.2 (b.node l)) (u.2 (b.atom i)) *
      d.L (u.2 (b.node l)) (u.2 (b.atom i)) (u.2 (b.node (i::l)))) * tree u l

def twig (u : Assign W D) (l : List I) := d.N l u.1 (u.2 (b.node l)) * tree b d u l

def row (u : Assign W D) := d.T u.1 *
  (b.names.seq.map (fun w => d.M u.1 (u.2 w))).prod *
  (b.pos.map (leaf b d u)).prod * (b.neg.map (twig b d u)).prod

variable [Fintype D]

def pick (r : D) := ∑ z, d.M r z
def pull (r : D) := ∑ z, d.M r z * ∑ a, d.G z a
def push (r : D) := ∑ x, ∑ y, d.K r x y * ∑ z, d.L x y z
def chain (r : D) (l : List I) := ∑ z, d.N l r z * ∑ a, d.N l a z

def plus (r : D) (l : List I) :=
  (∑ z, d.P l z) * (∑ z, d.M r z * d.P l z) ^ (b.copies - 1) *
    (pull d r ^ l.length) ^ b.copies

def minus (r : D) (l : List I) :=
  chain d r l * (∑ z, d.N l r z) ^ (b.copies - 2) *
    ((∑ z, d.B z) * push d r ^ l.length) ^ b.copies

def roots (r : D) := d.T r ^ b.copies *
  (pick d r ^ b.names.seq.length) ^ b.copies *
  (b.pos.map (plus b d r)).prod * (b.neg.map (minus b d r)).prod

variable [Fintype W]
def left := (∑ u, row b d u)^b.copies
def right := ∑ r, roots b d r
def diagonal := ∑ r, d.T r * pick d r ^ b.names.seq.length

#print axioms Plan.two
end
end Bag.Effective.Mesh
