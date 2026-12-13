import Bag.EffectiveFiber

/- Local Gibbs estimates for branches whose sampled values may repeat.
   All positivity requirements are restricted to the sampled rows. -/
namespace Bag.Sample
open Finset Real
open scoped Classical
noncomputable section

variable (s : Sample)

def logMean (f : s.Ω → ℕ) := s.mean (fun i => log (f i : ℝ))

theorem logMean_mul (f g : s.Ω → ℕ)
    (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i) :
    s.logMean (fun i => f i * g i) = s.logMean f + s.logMean g := by
  unfold logMean
  rw [← mean_add]
  refine s.mean_congr fun i => ?_
  rw [Nat.cast_mul,log_mul (Nat.cast_pos.mpr (hf i)).ne' (Nat.cast_pos.mpr (hg i)).ne']

theorem logMean_mono {f g : s.Ω → ℕ}
    (hf : ∀ i, 0 < f i) (h : ∀ i, f i ≤ g i) :
    s.logMean f ≤ s.logMean g :=
  s.mean_mono (fun i => log_le_log (Nat.cast_pos.mpr (hf i)) (Nat.cast_le.mpr (h i)))

/-- Keep the summand selected by the observed middle variable. -/
theorem fiber_middle {A B : Type*} [Fintype B] (r : s.Ω → A) (z : s.Ω → B)
    (M : A → B → ℕ) (P : B → ℕ)
    (hm : ∀ i, 0 < M (r i) (z i)) (hp : ∀ i, 0 < P (z i)) :
    s.logMean (fun i => M (r i) (z i)) + s.logMean (fun i => P (z i)) ≤
      s.logMean (fun i => ∑ x, M (r i) x * P x) := by
  rw [← s.logMean_mul _ _ hm hp]
  exact s.logMean_mono (fun i => Nat.mul_pos (hm i) (hp i)) (fun i =>
    single_le_sum (f := fun x => M (r i) x * P x) (fun _ _ => Nat.zero_le _) (mem_univ (z i)))

/-- A two-edge branch conditioned on its middle observation. -/
theorem fiber_chain {A B C : Type*} [Fintype B] [Fintype C]
    (r : s.Ω → A) (z : s.Ω → B) (a : s.Ω → C) (M : A → B → ℕ) (G : B → C → ℕ)
    (hm : ∀ i, 0 < M (r i) (z i)) (hg : ∀ i, 0 < G (z i) (a i)) :
    H (s.obs z ⊔ s.obs a) - H (s.obs z) +
      s.logMean (fun i => M (r i) (z i)) + s.logMean (fun i => G (z i) (a i)) ≤
      s.logMean (fun i => ∑ x, M (r i) x * ∑ y, G x y) := by
  let P (x) := ∑ y, G x y
  have hp (i) : 0 < P (z i) := (hg i).trans_le
    (single_le_sum (f := G (z i)) (fun _ _ => Nat.zero_le _) (mem_univ (a i)))
  have h : H (s.obs z ⊔ s.obs a) - H (s.obs z) + s.logMean (fun i => G (z i) (a i))
      ≤ s.logMean (fun i => P (z i)) := s.cond_weight z a G hg
  rw [add_right_comm]
  exact (add_le_add_left h _).trans (by
    rw [add_comm]
    exact s.fiber_middle r z M P hm hp)

variable {D : Type*} [Fintype D]

theorem fiber_N (r z : s.Ω → D) (N : D → D → ℕ)
    (hn : ∀ i, 0 < N (r i) (z i)) :
    H (s.obs r) - H (s.obs z) + 2 * s.logMean (fun i => N (r i) (z i)) ≤
      s.logMean (fun i => ∑ x, N (r i) x * ∑ u, N u x) := by
  have e := s.fiber_chain r z r N (fun x u => N u x) hn hn
  rw [two_mul, ← add_assoc]
  exact le_trans (add_le_add_left (add_le_add_left (sub_le_sub_right
    (Info.mono (le_sup_right : s.obs r ≤ s.obs z ⊔ s.obs r)) _) _) _) e

theorem fiber_M (r z : s.Ω → D) (M : D → D → ℕ)
    (hm : ∀ i, 0 < M (r i) (z i)) :
    H (s.obs r ⊔ s.obs z) - H (s.obs r) + s.logMean (fun i => M (r i) (z i)) ≤
      s.logMean (fun i => ∑ x, M (r i) x) := s.cond_weight r z M hm

theorem fiber_MG (r z a : s.Ω → D) (M G : D → D → ℕ)
    (hm : ∀ i, 0 < M (r i) (z i)) (hg : ∀ i, 0 < G (z i) (a i)) :
    H (s.obs z ⊔ s.obs a) - H (s.obs z) +
      s.logMean (fun i => M (r i) (z i)) + s.logMean (fun i => G (z i) (a i)) ≤
      s.logMean (fun i => ∑ x, M (r i) x * ∑ y, G x y) :=
  s.fiber_chain r z a M G hm hg

theorem obs_pair {A B : Type*} (a : s.Ω → A) (b : s.Ω → B) :
    s.obs (fun i => (a i, b i)) = s.obs a ⊔ s.obs b := by
  apply le_antisymm <;> apply Var.le <;> intro i j e
  · exact observed.mpr (Prod.ext (observed.mp (Var.joint.mp e).1) (observed.mp (Var.joint.mp e).2))
  · exact Var.joint.mpr ⟨observed.mpr (congrArg Prod.fst (observed.mp e)),
                        observed.mpr (congrArg Prod.snd (observed.mp e))⟩

theorem fiber_KL (r a b z : s.Ω → D) (K L : D → D → D → ℕ)
    (hk : ∀ i, 0 < K (r i) (a i) (b i)) (hl : ∀ i, 0 < L (a i) (b i) (z i)) :
    H ((s.obs a ⊔ s.obs b) ⊔ s.obs z) - H (s.obs a ⊔ s.obs b) +
      s.logMean (fun i => K (r i) (a i) (b i)) + s.logMean (fun i => L (a i) (b i) (z i)) ≤
      s.logMean (fun i => ∑ x, ∑ y, K (r i) x y * ∑ v, L x y v) := by
  simpa only [obs_pair, Fintype.sum_prod_type] using
    s.fiber_chain r (fun i => (a i,b i)) z (fun t p => K t p.1 p.2)
      (fun p => L p.1 p.2) hk hl

theorem fiber_MP (r z : s.Ω → D) (M : D → D → ℕ) (P : D → ℕ)
    (hm : ∀ i, 0 < M (r i) (z i)) (hp : ∀ i, 0 < P (z i)) :
    s.logMean (fun i => P (z i)) ≤ s.logMean (fun i => ∑ x, M (r i) x * P x) := by
  refine s.logMean_mono hp fun i => ?_
  exact (Nat.le_mul_of_pos_left _ (hm i)).trans
    (single_le_sum (f := fun x => M (r i) x * P x) (fun _ _ => Nat.zero_le _) (mem_univ (z i)))

#print axioms logMean_mul
#print axioms logMean_mono
#print axioms fiber_middle
#print axioms fiber_chain
#print axioms obs_pair
#print axioms fiber_N
#print axioms fiber_M
#print axioms fiber_MG
#print axioms fiber_KL
#print axioms fiber_MP
end
end Bag.Sample
