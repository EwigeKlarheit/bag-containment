import Bag.Hash
namespace Bag.Sample
open Finset Real
open scoped Classical
noncomputable section

namespace Var
variable {s : Sample} (z m : s.Var)

theorem slice (a : s.Var) (i : s.Ω) :
    (a ⊔ m).mass i = ∑ j ∈ m.fiber i, if a.same j i then s.p j else 0 := by
  rw [← sum_filter,mass]
  congr 1
  ext j; simp only [member,joint,mem_filter,and_comm]

theorem one_slice (i j : s.Ω) :
    (∑ f : z.Tables m, if (z.hash m f).same j i then s.p j else 0) ≤
      (Fintype.card (z.Tables m):ℝ) *
      ((if z.same j i then s.p j else 0) + exp 1 * z.prob m i * s.p j) := by
  by_cases eq : z.same j i
  · have r : 0 ≤ exp 1 * z.prob m i * s.p j :=
      (mul_pos (mul_pos (exp_pos _) (z.positive m i)) (s.pos j)).le
    rw [if_pos eq]
    apply le_trans (b:=∑ _ : z.Tables m, s.p j)
    · apply sum_le_sum; intro f _; split <;> [exact le_rfl;exact (s.pos j).le]
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right r) (Nat.cast_nonneg _)
  have h := mul_le_mul_of_nonneg_right (z.collision m (i:=i) (j:=j)
    (fun g => eq (sym g))) (s.pos j).le
  rw [if_neg eq,zero_add]
  simpa only [sum_mul,ite_mul,one_mul,zero_mul,mul_assoc] using h

theorem total_collision (i : s.Ω) :
    (∑ f : z.Tables m, (z.hash m f ⊔ m).mass i) ≤
      (Fintype.card (z.Tables m):ℝ) * ((1+exp 1)*(z ⊔ m).mass i) := by
  simp only [slice]
  rw [sum_comm]
  apply le_trans (sum_le_sum (fun j _ => z.one_slice m i j))
  rw [← mul_sum,sum_add_distrib,← mul_sum,← slice]
  change _ * (_ + _ * m.mass i) ≤ _ * ((1+_) * _)
  rw [prob,mul_assoc,div_mul_cancel₀ _ (m.mpos i).ne',add_mul,one_mul]

def excess (f : z.Tables m) (i : s.Ω) :=
  (z.hash m f ⊔ m).mass i / (z ⊔ m).mass i

theorem target :
    ∃ f : z.Tables m, s.mean (z.excess m f) ≤ 1+exp 1 := by
  have one (i : s.Ω) : ∑ f : z.Tables m, z.excess m f i ≤
      ∑ _ : z.Tables m, (1+exp 1) := by
    unfold excess
    rw [← sum_by,sum_const,card_univ,nsmul_eq_mul,div_le_iff₀ ((z⊔m).mpos i),mul_assoc]
    exact z.total_collision m i
  have cap : (∑ f : z.Tables m, s.mean (z.excess m f)) ≤ ∑ _ : z.Tables m, (1+exp 1) := by
    calc
      _ = ∑ i, s.p i * ∑ f : z.Tables m, z.excess m f i := by
        simp only [mean,mul_sum]; rw [sum_comm]
      _ ≤ _ := (s.mean_mono (fun i => one i)).trans_eq (s.mean_const _)
  obtain ⟨f,_,eq⟩ := exists_le_of_sum_le (show (univ:Finset (z.Tables m)).Nonempty from
    ⟨(fun _ => 0),mem_univ _⟩) cap
  exact ⟨f,eq⟩

theorem one_hash : ∃ D : s.Var,
    C z m - exp 1 ≤ C D m ∧
    ∀ δ : ℝ, 0 < δ → H D ≤ extra δ + log 2 + (1+δ)*C z m ∧
      C D z ≤ extra δ + δ*C z m := by
  obtain ⟨f,h⟩ := z.target m
  refine ⟨z.hash m f,?_,fun _ d => z.ceilings m f d⟩
  have le : C z m - C (z.hash m f) m ≤ s.mean (z.excess m f) - 1 := by
    rw [C,C,sub_sub_sub_cancel_right,height,height,← mean_sub,← s.mean_const 1,← mean_sub]
    refine s.mean_mono (fun i => ?_)
    have pos := (z.hash m f ⊔ m).mpos i
    have low := (z ⊔ m).mpos i
    have bound := log_le_sub_one_of_pos (div_pos pos low)
    rw [log_div pos.ne' low.ne'] at bound
    unfold excess; linarith only [bound]
  linarith only [h,le]

#print axioms one_hash
end Var
end
end Bag.Sample
