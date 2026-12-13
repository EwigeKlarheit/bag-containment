import Bag.Growth

namespace Bag
open Start

/-- The multiplier d is encoded by the exponents at its two endpoints. -/
inductive Action
  | stay | inc₂ | inc₃ | dec₂ | dec₃
  deriving DecidableEq

def Action.u₀ : Action → ℕ | .dec₂ => 1 | _ => 0
def Action.v₀ : Action → ℕ | .dec₃ => 1 | _ => 0
def Action.u₁ : Action → ℕ | .inc₂ => 1 | _ => 0
def Action.v₁ : Action → ℕ | .inc₃ => 1 | _ => 0
def Action.level : Action → ℕ | .stay => 0 | _ => 1

def Shifted (a : Action) (u v w t : ℕ) : Prop :=
  ∃ x y, u = a.u₀+x ∧ v = a.v₀+y ∧ w = a.u₁+x ∧ t = a.v₁+y

theorem offset (a : Action) : a.u₀+a.v₀ ≤ a.level ∧ a.u₁+a.v₁ ≤ a.level ∧ a.level ≤ 1 ∧
    (a.u₀+a.v₀ = a.level ∨ a.u₁+a.v₁ = a.level) := by
  cases a <;> decide

theorem two_residue (u v : ℕ) : code u v % 2 = 0 ↔ u ≠ 0 := by
  cases u with
  | zero => simp [code,Nat.pow_mod 3 v 2]
  | succ u =>
    rw [code,pow_succ,Nat.mul_right_comm]
    simp

theorem three_residue (u v : ℕ) : code u v % 3 = 0 ↔ v ≠ 0 := by
  have nn (x : ℕ) : 2^x % 3 ≠ 0 := by
    induction x with
    | zero => decide
    | succ x ih =>
      rw [pow_succ,Nat.mul_mod]; omega
  cases v with
  | zero => simp [code,nn u]
  | succ v =>
    rw [code,pow_succ,← Nat.mul_assoc]
    simp

variable {α : Type*} [SemilatticeSup α] [OrderBot α] [Info α]
variable {b : Frame α} {e : ℝ} {A B G : Arr α} {s : Start b e}
variable {S T Y Z R : Ix → α} {a : Action} {u v w t n : ℕ}

/-- Finitely many residue variables, read using natural indices. -/
structure Residue (s : Start b e) (Z : Ix → α) (p : ℕ) where
  pos : 0 < p
  D : Fin p → Ix → α
  loc : ∀ r, LocalVar b e (D r)
  init : ∀ i, C (Z i) (D ⟨0,pos⟩ i) ≤ e
  rot : ∀ r : Fin p, Carry s.zero (D r) (D ⟨(r.val+1)%p, Nat.mod_lt _ pos⟩) e

variable {p : ℕ}
def Residue.get (r : Residue s Z p) (j : ℕ) := r.D ⟨j%p, Nat.mod_lt _ r.pos⟩

theorem Residue.begin0 (r : Residue s Z p) (i : Ix) : C (Z i) (r.get 0 i) ≤ e := by
  simpa [get] using r.init i

theorem Residue.shift (r : Residue s Z p) : Shift r.get s.zero 1 e := by
  intro j i h ih
  have rot : Carry s.zero (r.D ⟨j%p,Nat.mod_lt _ r.pos⟩)
      (r.D ⟨(j%p+1)%p,Nat.mod_lt _ r.pos⟩) e := r.rot ⟨j%p,Nat.mod_lt _ r.pos⟩
  simpa only [Nat.mod_add_mod,get] using rot ih

/-- One of the ten original generator arrays, with its origin equation. -/
structure Generator (s : Start b e) (Z : Ix → α) (a : Action) where
  G : Arr α
  good : Good b e G
  fixed : Carry G Z Z e
  box : Box G (s.W a.u₀ a.v₀) (s.W a.u₁ a.v₁) e

structure Lane (g : Generator s Z a) (Y T : Ix → α) where
  R : Ix → α
  loc : LocalVar b e R
  send : Carry g.G Y R e
  inc : ∀ i, C (R i) (T i) ≤ e

theorem Lane.port {g : Generator s Z a} (lane : Lane g Y T) (move : Shifted a u v w t)
    (p : u+v ≤ n) (q : w+t ≤ n) :
    BasePort s Y Z T g.G lane.R u v w t n := by
  obtain ⟨x,y,eq1,eq2,eq3,eq4⟩ := move
  obtain ⟨h₁,h₂,h₃,h₄⟩ := offset a
  exact ⟨g.good, ⟨a.u₀,a.v₀,a.u₁,a.v₁,x,y,a.level,h₁,h₂,h₃,by omega,
      eq1,eq2,eq3,eq4,g.box⟩,lane.loc,lane.send,g.fixed,lane.inc⟩

/-- These data only involve the original variables of one outcome. -/
structure Exit (s : Start b e) (Z : Ix → α) (a : Action) (T : Ix → α) where
  Y : Ix → α
  loc : LocalVar b e Y
  g₀ : Generator s Z a
  g₁ : Generator s Z a
  l₀ : Lane g₀ Y T
  l₁ : Lane g₁ Y T
  sep : ∀ i, I (l₀.R i) (l₁.R i) ≤ e

def Exit.event (r : Exit s Z a T) (sel : Chosen s S r.Y Z u v) (move : Shifted a u v w t)
    (p : u+v ≤ n) (q : w+t ≤ n) : Event s S T Z u v w t n :=
  ⟨r.Y,r.g₀.G,r.g₁.G,r.l₀.R,r.l₁.R,r.loc,sel,r.l₀.port move p q,r.l₁.port move p q,r.sep⟩

end Bag
