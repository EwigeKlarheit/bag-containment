import Bag.Copy
import Mathlib.Algebra.Order.Ring.GeomSum

namespace Bag.Sample
open Real Finset
open scoped Classical
noncomputable section
variable {s : Sample}

theorem code_bound {β : Type*} (a : s.Var) (f : s.Ω → β) (h : a ≤ s.obs f)
    (T : Finset β) (range' : ∀ i, f i ∈ T) (q : β → ℝ)
    (pos : ∀ x, 0 < q x) (norm : ∑ x ∈ T, q x ≤ 1) :
    H a ≤ s.mean (fun i => -log (q (f i))) := by
  apply a.gibbs _ (fun i => pos (f i))
  rw [← sum_fiberwise_of_maps_to (t:=T) (g:=f) (fun i _ => range' i)]
  refine (sum_le_sum ?_).trans norm
  intro y _
  let S := univ.filter (fun i => f i = y)
  have bound := a.bound S (by
    intro i hi j hj
    apply Var.rel h
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  calc
    _ = ∑ i ∈ S, s.p i / a.mass i * q y :=
      sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])
    _ ≤ q y := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right bound (pos y).le).trans_eq (one_mul _)

abbrev Word := Σ _ : ℕ, ℕ

def extra (δ : ℝ) := -log (1 - exp (-δ))
theorem extra_nonneg {δ : ℝ} (h : 0 < δ) : 0 ≤ extra δ := by
  unfold extra
  exact neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr (exp_lt_one_iff.mpr (by linarith)).le)
    (sub_le_self _ (exp_pos _).le))

theorem prefix_bound (a : s.Var) (b : ℕ → ℕ) (pb : ∀ i, 0 < b i)
    (f g : s.Ω → ℕ) (lt : ∀ i, g i < b (f i))
    (cost : a ≤ s.obs (fun i => (⟨f i,g i⟩:Word))) {δ : ℝ} (d : 0 < δ) :
    H a ≤ s.mean (fun i => extra δ + δ * (f i:ℝ) + log (b (f i):ℝ)) := by
  let n := univ.sup f + 1
  let r := exp (-δ)
  have pos := exp_pos (-δ)
  have nz : 0 < 1-r := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos d))
  have pc (i : ℕ) : 0 < (b i:ℝ) := by exact_mod_cast pb i
  let T := (range n).sigma (fun i => range (b i))
  let q := fun w : Word => (1-r) * r^w.1 / (b w.1:ℝ)
  have valid : ∀ i, (⟨f i,g i⟩:Word) ∈ T := fun i =>
    mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (mem_univ i))),mem_range.mpr (lt i)⟩
  have qp : ∀ x, 0 < q x := fun x => div_pos (mul_pos nz (pow_pos pos _)) (pc _)
  have sums : ∑ x ∈ T, q x ≤ 1 := by
    unfold T
    rw [sum_sigma]
    calc
      _ = ∑ i ∈ range n, (1-r)*r^i := by
        apply sum_congr rfl
        intro i _
        change ∑ _ ∈ range (b i), (1-r)*r^i / (b i:ℝ) = _
        rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ (pc _).ne']
      _ ≤ 1 := by
        rw [← mul_sum,mul_neg_geom_sum]
        exact sub_le_self _ (pow_pos pos _).le
  refine (code_bound a _ cost T valid q qp sums).trans_eq ?_
  apply s.mean_congr
  intro i
  change -log ((1-r)*r^(f i) / (b (f i):ℝ)) = _
  rw [log_div (mul_pos nz (pow_pos pos _)).ne' (pc _).ne',log_mul nz.ne' (pow_pos pos _).ne',log_pow]
  dsimp only [r,extra]
  rw [log_exp]; ring

def bins (u : ℕ) := ⌈exp (u:ℝ)⌉₊
theorem bins_pos (u : ℕ) : 0 < bins u := Nat.ceil_pos.mpr (exp_pos _)
theorem bins_real (u : ℕ) : 0 < (bins u:ℝ) := by exact_mod_cast bins_pos u

theorem bins_small (u : ℕ) : log (bins u:ℝ) ≤ log 2 + u := by
  have b : (bins u:ℝ) ≤ 2*exp (u:ℝ) := by
    have h := Nat.ceil_lt_add_one (exp_pos (u:ℝ)).le
    have x := Real.one_le_exp (by positivity : 0 ≤ (u:ℝ))
    unfold bins; linarith
  have e := log_le_log (bins_real u) b
  rwa [log_mul (by norm_num : (2:ℝ) ≠ 0) (exp_pos _).ne',log_exp] at e

namespace Var
variable (z m : s.Var)
def length (i : s.Ω) := ⌊-log (z.prob m i)⌋₊

theorem length_le (i : s.Ω) : (z.length m i:ℝ) ≤ -log (z.prob m i) :=
  Nat.floor_le (neg_nonneg.mpr (log_nonpos (z.positive m i).le (z.max_one m i)))

theorem cheap (i : s.Ω) : 1 / (bins (z.length m i):ℝ) ≤ exp 1 * z.prob m i := by
  have h : - (z.length m i:ℝ) ≤ 1 + log (z.prob m i) := by
    unfold length
    linarith only [Nat.lt_floor_add_one (-log (z.prob m i))]
  have w := exp_le_exp.mpr h
  rw [exp_neg,exp_add,exp_log (z.positive _ _)] at w
  have t := one_div_le_one_div_of_le (exp_pos _) (Nat.le_ceil (exp (z.length m i:ℝ)))
  rw [one_div,one_div] at t
  rw [one_div]; exact t.trans w

theorem length_ent {δ : ℝ} (d : 0 < δ) :
    H (s.obs (z.length m)) ≤ extra δ + δ * C z m := by
  have h := prefix_bound (s.obs (z.length m)) (fun _ => 1) (fun _ => Nat.one_pos)
    (z.length m) (fun _ => 0) (fun _ => Nat.one_pos)
    (Var.le fun q => congrArg Sigma.fst (observed.mp q)) d
  refine h.trans ?_
  conv_rhs => rw [← s.mean_const (extra δ),given,mean,mean,mul_sum,← sum_add_distrib]
  unfold mean
  refine sum_le_sum fun i _ => ?_
  simp only [Nat.cast_one,log_one,add_zero]
  have p := mul_le_mul_of_nonneg_left (z.length_le m i) (mul_pos (s.pos i) d).le
  linarith only [p]

theorem message_ent (g : s.Ω → ℕ) (lt : ∀ i, g i < bins (z.length m i)) {δ : ℝ} (d : 0 < δ) :
    H (s.obs (fun i => (⟨z.length m i,g i⟩ : Word))) ≤ extra δ + log 2 + (1+δ)*C z m := by
  refine (prefix_bound _ bins bins_pos _ g lt le_rfl d).trans ?_
  conv_rhs => rw [← s.mean_const (extra δ+log 2),given,mean,mean,mul_sum,← sum_add_distrib]
  unfold mean
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (1+δ),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (s.pos _).le
  linarith only [bins_small (z.length m i),z.length_le m i,
    mul_le_mul_of_nonneg_left (z.length_le m i) d.le]

end Var
end
end Bag.Sample
