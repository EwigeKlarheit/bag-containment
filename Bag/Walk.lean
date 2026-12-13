import Bag.Block

namespace Bag.Reg

variable {σ : Type} {p : σ → Ins σ}

/-- Exactly n firings followed by a halt instruction. -/
inductive Ends (p : σ → Ins σ) : ℕ → σ → ℕ → ℕ → Prop where
  | stop {s u v} : p s = .halt → Ends p 0 s u v
  | more {s u v d w z n} : Fires (p s) u v d w z →
      Ends p n d w z → Ends p (n+1) s u v

variable {s t r : σ} {n m u v w z a b : ℕ}

theorem deterministic {op : Ins σ}
    (h : Fires op u v s w z) (g : Fires op u v t a b) : s = t ∧ w = a ∧ z = b := by
  cases h <;> cases g <;> exact ⟨rfl,rfl,rfl⟩

theorem Walk.peel (h : Walk p m s u v t w z) (e : Ends p n s u v) :
    ∃ k, n = k+m ∧ Ends p k t w z := by
  induction h generalizing n with
  | nil => exact ⟨n,rfl,e⟩
  | cons f _ ih =>
    cases e with
    | stop h => rw [h] at f; cases f
    | more f' e =>
      obtain ⟨rfl,rfl,rfl⟩ := deterministic f f'
      obtain ⟨k,rfl,yes⟩ := ih e
      exact ⟨k,rfl,yes⟩

theorem Walk.before_stop (h : Walk p m s u v t w z) (e : Ends p n t w z) :
    Ends p (n+m) s u v := by
  induction h with
  | nil => exact e
  | cons f _ ih => exact .more f (ih e)

theorem Walk.then_walk (h : Walk p m s u v t w z) (e : Walk p n t w z r a b) :
    Walk p (n+m) s u v r a b := by
  induction h with
  | nil => exact e
  | cons f _ ih => exact .cons f (ih e)

theorem Progress.chain (h : Progress p s u v t w z) (k : Progress p t w z r a b) :
    Progress p s u v r a b := by
  obtain ⟨m,h⟩ := h
  obtain ⟨n,k⟩ := k
  exact ⟨n+1+m,h.then_walk k⟩

theorem Progress.shrink (h : Progress p s u v t w z) (e : Ends p n s u v) :
    ∃ k, k < n ∧ Ends p k t w z := by
  obtain ⟨m,h⟩ := h
  obtain ⟨k,rfl,yes⟩ := h.peel e
  exact ⟨k,by omega,yes⟩

theorem Progress.before_stop (h : Progress p s u v t w z) (e : Ends p n t w z) :
    ∃ k, Ends p k s u v := by
  obtain ⟨m,h⟩ := h
  exact ⟨n+(m+1),h.before_stop e⟩

end Bag.Reg
