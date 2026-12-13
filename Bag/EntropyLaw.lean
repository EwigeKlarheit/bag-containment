import Bag.Extension

namespace Bag
variable {σ : Type*} [Fintype σ]

/-- Unconditional nonhalting direction on all finite samples with positive
    real weights, including all nonuniform distributions on their supports. -/
theorem entropy_sound (prog : σ → Ins σ) (i : σ) (h : ¬ Stops prog i)
    (s : Sample) (v : Values (St σ) s.Var) : Law prog i v :=
  s.extends_all.sound prog i h v

/-- Finite-prefix version. The excess in the actual entropy inequality
    grows by at least `2^(128*n)` over a legal prefix of `n` instructions. -/
theorem entropy_growth {prog : σ → Ins σ} (r : Run prog) (s : Sample)
    (v : Values (St σ) s.Var) (n : ℕ) (h : ∀ k < n, r.fires k) :
    ∃ i : Ix, (2:ℝ)^(128*n) * (v.signal (r.pc 0,0) - 10^30 * (v.penalty (slow prog)).val) +
      budget (v.penalty (slow prog)).val (128*n) ≤ H (v.X (r.pc n,0) i) := by
  obtain ⟨I,hI,f,p⟩ := s.extends_all.embeds
  letI : Info (Finset ℕ) := I
  letI : Extract (Finset ℕ) := hI
  let w := v.map f
  let t := r.trace w.X (w.prepare (slow prog)).data (w.prepare (slow prog)).z
  obtain ⟨i,j,_,lo⟩ := t.finite_growth (128*n)
    (r.events w.X (w.prepare (slow prog)).z (w.valid (slow prog)) n h)
  have upper := lo.trans (jh _ _ _)
  have tick : ticks (128*n) = n := by unfold ticks; omega
  have ph : phase (128*n) = 0 := Fin.ext (by simp [phase])
  have state : t.states (128*n) i = f (v.X (r.pc n,0) i) := by
    change f (v.X (r.pc (ticks (128*n)),phase (128*n)) i) = _
    rw [tick,ph]
  have sig : t.signal = v.signal (r.pc 0,0) :=
    (p.signal v (r.pc 0,0)).trans (one_mul _)
  have cost : (w.penalty (slow prog)).val = (v.penalty (slow prog)).val :=
    (p.penalty v (slow prog)).trans (one_mul _)
  rw [state,p.single,one_mul,sig,cost] at upper
  exact ⟨i,upper⟩

theorem entropy_huge {prog : σ → Ins σ} (r : Run prog) (s : Sample)
    (v : Values (St σ) s.Var) (n : ℕ) (h : ∀ k < n, r.fires k)
    (gap : 1 + 10^30 * (v.penalty (slow prog)).val < v.signal (r.pc 0,0)) :
    ∃ i, (2:ℝ)^(128*n) < H (v.X (r.pc n,0) i) := by
  obtain ⟨i,hi⟩ := entropy_growth r s v n h
  have cost := (v.penalty (slow prog)).nonneg
  have pos : 0 ≤ budget (v.penalty (slow prog)).val (128*n) := by unfold budget; positivity
  have gt := mul_lt_mul_of_pos_left (lt_sub_iff_add_lt.mpr gap)
    (show 0 < (2:ℝ)^(128*n) by positivity)
  rw [mul_one] at gt
  exact ⟨i,gt.trans_le ((le_add_of_nonneg_right pos).trans hi)⟩

#print axioms entropy_sound
#print axioms entropy_growth
#print axioms entropy_huge
end Bag
