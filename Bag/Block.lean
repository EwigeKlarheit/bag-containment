import Bag.Instruction

namespace Bag.Reg
variable {σ : Type}

/-- n actual firings. No positive path starts at a halt instruction. -/
inductive Walk (p : σ → Ins σ) : ℕ → σ → ℕ → ℕ → σ → ℕ → ℕ → Prop where
  | nil (s u v) : Walk p 0 s u v s u v
  | cons {s u v t a b n d w z} : Fires (p s) u v t a b →
      Walk p n t a b d w z → Walk p (n+1) s u v d w z

def Progress (p : σ → Ins σ) (s : σ) (u v : ℕ) (d : σ) (w z : ℕ) :=
  ∃ n : ℕ, Walk p (n+1) s u v d w z

structure Block where
  L : Type
  [fin : Fintype L]
  start : L
  code : L → Ins (L ⊕ Bool)

attribute [instance] Block.fin

def Fits (b : Block) (p : σ → Ins σ) (j : b.L → σ) (ret : Bool → σ) :=
  ∀ a : b.L, p (j a) = (b.code a).map (Sum.elim j ret)

def Multiply (b : Block) (k : ℕ) : Prop :=
  ∀ {σ : Type} (p : σ → Ins σ) (j : b.L → σ) (ret : Bool → σ), Fits b p j ret →
  ∀ x : ℕ, Progress p (j b.start) x 0 (ret false) (k*x) 0

def Divide (b : Block) (k : ℕ) : Prop :=
  ∀ {σ : Type} (p : σ → Ins σ) (j : b.L → σ) (ret : Bool → σ), Fits b p j ret →
  ∀ x : ℕ, (k ∣ x → Progress p (j b.start) x 0 (ret true) (x/k) 0) ∧
    (¬ k ∣ x → Progress p (j b.start) x 0 (ret false) x 0)

end Bag.Reg
