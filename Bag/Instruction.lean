import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Basic

namespace Bag

inductive Ins (σ : Type*) where
  | halt
  | stay (next : σ)
  | add₂ (next : σ)
  | add₃ (next : σ)
  | test₂ (zero pos : σ)
  | test₃ (zero pos : σ)

variable {σ : Type*}

/-- A single step, defined directly on natural-number registers. -/
inductive Fires : Ins σ → ℕ → ℕ → σ → ℕ → ℕ → Prop
  | hold (d u v) : Fires (.stay d) u v d u v
  | plus₂ (d u v) : Fires (.add₂ d) u v d (u+1) v
  | plus₃ (d u v) : Fires (.add₃ d) u v d u (v+1)
  | empty₂ (d k v) : Fires (.test₂ d k) 0 v d 0 v
  | empty₃ (d k u) : Fires (.test₃ d k) u 0 d u 0
  | minus₂ (d k u v) : Fires (.test₂ d k) (u+1) v k u v
  | minus₃ (d k u v) : Fires (.test₃ d k) u (v+1) k u v

variable {τ : Type*}
def Ins.map (f : σ → τ) : Ins σ → Ins τ
  | .halt => .halt
  | .stay d => .stay (f d)
  | .add₂ d => .add₂ (f d)
  | .add₃ d => .add₃ (f d)
  | .test₂ d k => .test₂ (f d) (f k)
  | .test₃ d k => .test₃ (f d) (f k)

variable {u v w t : ℕ} {op : Ins σ} {d : σ}

theorem Fires.map (h : Fires op u v d w t) (f : σ → τ) :
    Fires (op.map f) u v (f d) w t := by
  cases h <;> simp only [Ins.map] <;> constructor

end Bag
