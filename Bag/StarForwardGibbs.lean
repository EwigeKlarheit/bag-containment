import Bag.Star

/- Variational bounds on a fixed finite positive sample. The bound on a
   conditional entropy uses the same cardinality cap throughout each fiber. -/
namespace Bag.Sample
open Finset Real
open scoped Classical
noncomputable section

variable (s : Sample)

theorem outcome_exists : Nonempty s.Ω := by
  by_contra empty
  letI : IsEmpty s.Ω := not_nonempty_iff.mp empty
  have h := s.norm
  simp at h

def rowEntropy := s.mean (fun i => -log (s.p i))

theorem mean_scale (a : ℝ) (f : s.Ω → ℝ) :
    s.mean (fun i => a * f i) = a * s.mean f := by
  rw [mean,mean,mul_sum]
  exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)

theorem gibbs_rows (q : s.Ω → ℝ) (pos : ∀ i, 0 < q i) (norm : ∑ i, q i ≤ 1) :
    s.rowEntropy ≤ s.mean (fun i => -log (q i)) := by
  have eq (i : s.Ω) : (s.obs id).mass i = s.p i := by simp [Var.mass_iff]
  have bound := (s.obs id).gibbs q pos (by
    simp only [eq,div_self (s.pos _).ne',one_mul]
    exact norm)
  change H (s.obs id) ≤ s.mean (fun i => -log (q i)) at bound
  simpa only [Var.height,eq,rowEntropy] using bound

/-- For arbitrary positive weights on the sampled rows, their total mass
    may be bounded by the mass of a larger family. -/
theorem log_partition (W : s.Ω → ℕ) (pos : ∀ i, 0 < W i)
    (m : ℕ) (total : ∑ i, W i ≤ m) :
    0 < m ∧ s.rowEntropy + s.mean (fun i => log (W i : ℝ)) ≤ log (m : ℝ) := by
  obtain ⟨i⟩ := s.outcome_exists
  have pm : 0 < m := (pos i).trans_le ((single_le_sum (f:=W)
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans total)
  have hp : 0 < (m : ℝ) := by exact_mod_cast pm
  have hw (j : s.Ω) : 0 < (W j : ℝ) := by exact_mod_cast pos j
  have b := s.gibbs_rows (fun j => (W j : ℝ) / m) (fun j => div_pos (hw j) hp) (by
    rw [← sum_by,div_le_one hp,← Nat.cast_sum]; exact_mod_cast total)
  simp only [log_div (hw _).ne' hp.ne',neg_sub,mean_sub,mean_const] at b
  exact ⟨pm,le_sub_iff_add_le.mp b⟩

/-- Entropy is bounded by the logarithm of any total integer weight
    assigning positive weight to every value of the observation. -/
theorem log_total {β : Type*} [Fintype β] (y : s.Ω → β) (W : β → ℕ)
    (pos : ∀ i, 0 < W (y i)) :
    0 < ∑ a, W a ∧ H (s.obs y) ≤ log ((∑ a, W a) : ℕ) := by
  let v := s.obs y
  obtain ⟨i⟩ := s.outcome_exists
  have pm : 0 < ∑ a, W a := (pos i).trans_le (single_le_sum
    (f:=W) (fun _ _ => Nat.zero_le _) (mem_univ (y i)))
  let m := ((∑ a, W a) : ℕ)
  have hp : 0 < (m : ℝ) := by exact_mod_cast pm
  have total : ∑ j, s.p j / v.mass j ≤ (m : ℝ) := by
    unfold m
    rw [← sum_fiberwise univ y,Nat.cast_sum]
    refine sum_le_sum fun a _ => ?_
    rcases (univ.filter fun j => y j = a).eq_empty_or_nonempty with emp|⟨j,hj⟩
    · rw [emp,sum_empty]; exact Nat.cast_nonneg _
    have eq := (mem_filter.mp hj).2
    have ge : (1:ℝ) ≤ W a := by rw [← eq]; exact_mod_cast pos j
    apply le_trans _ ge
    apply v.bound
    intro u hu w hw
    exact observed.mpr ((mem_filter.mp hu).2.trans (mem_filter.mp hw).2.symm)
  have b := v.gibbs (fun _ => (m : ℝ)⁻¹) (fun _ => inv_pos.mpr hp) (by
    rw [← sum_mul,← div_eq_mul_inv,div_le_one hp]; exact total)
  change H v ≤ s.mean (fun _ => -log ((m : ℝ)⁻¹)) at b
  rw [mean_const,log_inv,neg_neg] at b
  exact ⟨pm,b⟩

theorem log_alphabet {β : Type*} [Fintype β] (y : s.Ω → β) :
    H (s.obs y) ≤ log (Fintype.card β : ℝ) := by
  simpa using (s.log_total y (fun _ => 1) (fun _ => Nat.zero_lt_one)).2

/-- A varying fiber bound gives an average logarithmic upper bound for
    conditional entropy. Integer multiplicity can only increase this cap. -/
theorem log_fibers (v : s.Var) (u : s.Ω → ℕ)
    (large : ∀ i, (v.fiber i).card ≤ u i)
    (same : ∀ {i j}, v.same i j → u i = u j) :
    (∀ i, 0 < u i) ∧ s.rowEntropy ≤ H v + s.mean (fun i => log (u i : ℝ)) := by
  have pos (i : s.Ω) : 0 < u i :=
    (card_pos.mpr ⟨i,Var.member.mpr (v.self i)⟩).trans_le (large i)
  have hp (i : s.Ω) : 0 < (u i : ℝ) := by exact_mod_cast pos i
  have sub : ∑ i, v.mass i / (u i : ℝ) ≤ 1 := by
    calc
      _ = ∑ i, (u i : ℝ)⁻¹ * v.mass i := sum_congr rfl (fun i _ => by rw [div_eq_mul_inv,mul_comm])
      _ ≤ ∑ j, s.p j := by
        rw [v.sweep]
        refine sum_le_sum fun j _ => ?_
        rw [univ_inter]
        apply mul_le_of_le_one_right (s.pos j).le
        calc
          _ = ∑ _i ∈ v.fiber j, (u j : ℝ)⁻¹ :=
            sum_congr rfl (fun i hi => by rw [same (Var.member.mp hi)])
          _ ≤ 1 := by
            rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_one (hp j)]
            exact_mod_cast large j
      _ = 1 := s.norm
  have t := s.gibbs_rows (fun i => v.mass i / (u i : ℝ))
    (fun i => div_pos (v.mpos i) (hp i)) sub
  simp only [log_div (v.mpos _).ne' (hp _).ne',sub_eq_add_neg,neg_add,neg_neg,mean_add] at t
  exact ⟨pos,t⟩

#print axioms log_partition
#print axioms log_total
#print axioms log_fibers
end
end Bag.Sample
