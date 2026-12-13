import Bag.Sentence
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Bag
noncomputable section
namespace Rank

open Module
variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem rank_id (a b : Submodule K V) :
    (finrank K ↥(a ⊔ b : Submodule K V):ℝ) + (finrank K ↥(a ⊓ b : Submodule K V):ℝ) =
      (finrank K a:ℝ) + (finrank K b:ℝ) := by
  exact_mod_cast a.finrank_sup_add_finrank_inf_eq b

instance info : Info (Submodule K V) where
  H a := finrank K a
  zero := by simp
  mono := fun h => by exact_mod_cast Submodule.finrank_mono h
  sub a b c := by
    have p := rank_id (a⊔c) (b⊔c)
    rw [show a ⊔ c ⊔ (b ⊔ c) = a ⊔ b ⊔ c by
      simp only [sup_left_comm,sup_comm,sup_idem]] at p
    apply le_trans _ p.le
    exact add_le_add le_rfl (by exact_mod_cast
      (Submodule.finrank_mono (show c ≤ (a⊔c) ⊓ (b⊔c) from le_inf le_sup_right le_sup_right)))

theorem h_rank (a : Submodule K V) : H a = (finrank K a:ℝ) := rfl

theorem common (a b : Submodule K V) : I a b = H (a ⊓ b) := by
  unfold I; simp only [h_rank]
  linarith only [rank_id a b]

theorem given (a b : Submodule K V) : C a b = H a - H (a ⊓ b) := by
  linarith only [common a b,i_eq a b]

/-- In a linear space, the extension is an actual intersection. -/
instance extract : Extract (Submodule K V) where
  make a b z := by
    refine ⟨(a⊔b) ⊓ z,(common ..).symm,?_,?_⟩
    · rw [given,← common,inf_right_comm,inf_eq_right.mpr (show a ≤ a⊔b from le_sup_left),← common]
      rw [sup_comm,i_chain]; ring
    · rw [given,← common,inf_right_comm,inf_eq_right.mpr (show b ≤ a⊔b from le_sup_right),← common]
      rw [i_chain]; ring

theorem zero_inter {a b : Submodule K V} (h : ∀ v, v ∈ a → v ∈ b → v = (0:V)) :
    I a b = 0 := by
  have eq : a ⊓ b = ⊥ := by
    apply bot_unique
    intro v hv
    exact (Submodule.mem_bot _).mpr (h v hv.1 hv.2)
  rw [common,eq,Info.zero]

variable {σ : Type*} [Fintype σ] {prog : σ → Ins σ} (r : Run prog)

theorem nonhalt (h : ∀ k, r.fires k) (v : Values (St σ) (Submodule K V)) :
    v.signal (r.pc 0,0) ≤ 10^30 * (v.penalty (slow prog)).val := universal r v h

#print axioms nonhalt
end Rank
end
end Bag
