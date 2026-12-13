import Bag.StarCounter

/- For the binary linear countermodels the log ratio cannot approach zero
   through small positive numbers. A strict violation has an integral bit gap. -/
namespace Bag.Form
open Sample Finset Real
open scoped Classical
noncomputable section
variable {I J : Type} {s : Sample}

def Binary (x : I → s.Var) : Prop :=
  ∀ t : Finset I, ∃ n : ℕ, ∀ i, (t.sup x).mass i = ((2 : ℝ)^n)⁻¹

theorem Binary.relabel {x : I → s.Var} (hx : Binary x) (u : J → I) : Binary (x ∘ u) := by
  intro t
  rw [← sup_image]
  exact hx _

theorem Binary.uniform {x : I → s.Var} (hx : Binary x) : Uniform x := by
  intro t i j
  obtain ⟨_,h⟩ := hx t
  exact (h i).trans (h j).symm

theorem uniform_relabel (f : I → s.Var)
    (flat : ∀ t : Finset I, ∃ n : ℕ, ∀ i, (t.sup f).mass i = ((2 : ℝ)^n)⁻¹)
    (u : J → I) : Uniform (f ∘ u) :=
  (Binary.relabel (x:=f) flat u).uniform

theorem Binary.list_bits {x : I → s.Var} (hx : Binary x) (L : List (Finset I)) :
    ∃ n : ℕ, evalList x L = n * log 2 := by
  induction L with
  | nil => exact ⟨0,by simp [evalList]⟩
  | cons S L ih =>
    obtain ⟨m,e⟩ := hx S
    obtain ⟨n,ih⟩ := ih
    have top : H (S.sup x) = m * log 2 := by
      rw [Var.height]
      simp only [e,log_inv,neg_neg,mean_const,log_pow]
    refine ⟨m+n,?_⟩
    change H (S.sup x) + evalList x L = _
    rw [top,ih,Nat.cast_add,add_mul]

variable (F : Form I) (x : I → s.Var) (hx : Binary x)
include hx

theorem bit_gap (bad : ¬ F.Good x) :
    ∃ n : ℕ, 0 < n ∧ evalList x F.neg - evalList x F.pos = n * log 2 := by
  obtain ⟨a,ha⟩ := hx.list_bits F.neg
  obtain ⟨b,hb⟩ := hx.list_bits F.pos
  have positive := log_pos (show (1:ℝ) < 2 by norm_num)
  have gt : b < a := by
    rw [Good,ha,hb,not_le,mul_lt_mul_iff_left₀ positive] at bad
    exact_mod_cast bad
  exact ⟨a-b,Nat.sub_pos_of_lt gt,by rw [ha,hb,Nat.cast_sub gt.le,sub_mul]⟩

variable [Fintype I]

theorem bit_ratio (bad : ¬ F.Good x) :
    ∃ n : ℕ, 0 < n ∧ F.left (supportDB x) = 2^n * F.right (supportDB x) := by
  obtain ⟨n,pos,gap⟩ := F.bit_gap x hx bad
  have r : (F.right (supportDB x) : ℝ) ≠ 0 := by
    rw [F.right_support x hx.uniform]
    exact (exp_pos _).ne'
  have ratio := F.support_ratio x hx.uniform
  rw [gap,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2),div_eq_iff r] at ratio
  exact ⟨n,pos,by exact_mod_cast ratio⟩

theorem double_gap (bad : ¬ F.Good x) :
    0 < F.right (supportDB x) ∧ 2 * F.right (supportDB x) ≤ F.left (supportDB x) := by
  obtain ⟨n,pos,e⟩ := F.bit_ratio x hx bad
  constructor
  · rw [← Nat.cast_pos (α:=ℝ),F.right_support x hx.uniform]
    exact exp_pos _
  · rw [e]
    apply Nat.mul_le_mul_right
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ n from pos)

#print axioms bit_ratio
#print axioms double_gap
end
end Bag.Form
