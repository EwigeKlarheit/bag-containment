import Bag.StarForwardRows

/- Variational bounds for noninjective observations. Grouping the sample
   by its joint observations counts each observed output at most once,
   even if distinct sample points induce the same two observations. -/
namespace Bag.Sample
open Finset Real
open scoped Classical
noncomputable section

variable (s : Sample) {A B : Type*} [Fintype B]

/-- The Gibbs bound in a varying fiber of an arbitrary observation. -/
theorem cond_weight (x : s.Ω → A) (y : s.Ω → B) (W : A → B → ℕ)
    (h : ∀ i, 0 < W (x i) (y i)) :
    H (s.obs x ⊔ s.obs y) - H (s.obs x) +
      s.mean (fun i => log (W (x i) (y i) : ℝ)) ≤
      s.mean (fun i => log ((∑ b, W (x i) b) : ℕ)) := by
  let a := s.obs x
  let c := a ⊔ s.obs y
  let n (i : s.Ω) : ℝ := ((∑ b, W (x i) b) : ℕ)
  let w (i : s.Ω) : ℝ := W (x i) (y i)
  have hw (i) : 0 < w i := by unfold w; exact_mod_cast h i
  have hn (i) : 0 < n i := by
    have e := (h i).trans_le (single_le_sum (f := W (x i))
      (fun _ _ => Nat.zero_le _) (mem_univ (y i)))
    unfold n
    exact_mod_cast e
  have local_sum (j) : ∑ i ∈ a.fiber j, s.p i / c.mass i * w i ≤ n j := by
    unfold n
    rw [← sum_fiberwise (a.fiber j) y, Nat.cast_sum]
    refine sum_le_sum fun b _ => ?_
    let T := (a.fiber j).filter fun i => y i = b
    have eq (i) (hi : i ∈ T) : x i = x j ∧ y i = b :=
      ⟨observed.mp (Var.member.mp (mem_filter.mp hi).1), (mem_filter.mp hi).2⟩
    have bound := c.bound T (by
      intro i hi k hk
      exact Var.joint.mpr
        ⟨observed.mpr ((eq i hi).1.trans (eq k hk).1.symm),
         observed.mpr ((eq i hi).2.trans (eq k hk).2.symm)⟩)
    calc
      _ = ∑ i ∈ T, s.p i / c.mass i * (W (x j) b : ℝ) :=
        sum_congr rfl fun i hi => by unfold w; rw [(eq i hi).1, (eq i hi).2]
      _ ≤ _ := by
        rw [← sum_mul]
        exact (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _)).trans_eq (one_mul _)
  let f (i : s.Ω) := s.p i / c.mass i * w i / n i
  have unit (j) : ∑ i ∈ a.fiber j, f i ≤ 1 := by
    calc
      _ = ∑ i ∈ a.fiber j, s.p i / c.mass i * w i / n j := by
        refine sum_congr rfl fun i hi => ?_
        have e : x i = x j := observed.mp (Var.member.mp hi)
        unfold f n
        rw [e]
      _ ≤ 1 := by rw [← sum_by, div_le_one (hn j)]; exact local_sum j
  let q (i : s.Ω) := a.mass i * w i / n i
  have norm : ∑ i, s.p i / c.mass i * q i ≤ 1 := by
    calc
      _ = ∑ i, f i * a.mass i := sum_congr rfl fun i _ => by unfold f q; ring
      _ ≤ ∑ j, s.p j := by
        rw [a.sweep]
        refine sum_le_sum fun j _ => ?_
        rw [univ_inter]
        exact mul_le_of_le_one_right (s.pos j).le (unit j)
      _ = 1 := s.norm
  have bound := c.gibbs q (fun i => div_pos (mul_pos (a.mpos i) (hw i)) (hn i)) norm
  have eq : H c ≤ H a - s.mean (fun i => log (w i)) + s.mean (fun i => log (n i)) := by
    refine bound.trans_eq ?_
    rw [Var.height, ← mean_sub, ← mean_add]
    refine s.mean_congr fun i => ?_
    unfold q
    rw [log_div (mul_pos (a.mpos i) (hw i)).ne' (hn i).ne',
        log_mul (a.mpos i).ne' (hw i).ne']
    ring
  change H c - H a + s.mean (fun i => log (w i)) ≤ s.mean (fun i => log (n i))
  linarith only [eq]

/-- Forget the conditioning variable, retaining output multiplicities. -/
theorem weight_bound (y : s.Ω → B) (W : B → ℕ) (h : ∀ i, 0 < W (y i)) :
    H (s.obs y) + s.mean (fun i => log (W (y i) : ℝ)) ≤
      log ((∑ b, W b) : ℕ) := by
  have e : s.obs (fun _ => ()) = ⊥ := le_bot_iff.mp (Var.le fun _ => observed.mpr rfl)
  simpa only [e, bot_sup_eq, Info.zero, sub_zero, mean_const] using
    s.cond_weight (fun _ => ()) y (fun _ => W) h

#print axioms cond_weight
#print axioms weight_bound
end
end Bag.Sample
