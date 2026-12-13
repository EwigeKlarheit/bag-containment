import Bag.Compression
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.Filter.Ultrafilter.Basic

namespace Bag
noncomputable section
open Filter Topology Real

def U : Ultrafilter ℕ := Ultrafilter.of atTop

def Rate (f : ℕ → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun n : ℕ => f n / ((n:ℝ)+1)) U.toFilter (𝓝 a)

namespace Rate
variable {f g : ℕ → ℝ} {a b : ℝ}

theorem congr (h : Rate f a) (p : ∀ n, f n = g n) : Rate g a := by
  rwa [← funext p]
theorem unique (h : Rate f a) (k : Rate f b) : a = b := tendsto_nhds_unique h k
theorem le (h : Rate f a) (k : Rate g b) (l : ∀ n, f n ≤ g n) : a ≤ b :=
  le_of_tendsto_of_tendsto' h k (fun n => div_le_div_of_nonneg_right (l n) (by positivity))

theorem plus (h : Rate f a) (k : Rate g b) : Rate (fun n => f n + g n) (a+b) := by
  unfold Rate at *
  simpa only [add_div] using h.add k

theorem minus (h : Rate f a) (k : Rate g b) : Rate (fun n => f n - g n) (a-b) := by
  unfold Rate at *
  simpa only [sub_div] using h.sub k

theorem mul (h : Rate f a) (t : ℝ) : Rate (fun n => t * f n) (t*a) := by
  unfold Rate at *
  simpa only [mul_div_assoc] using h.const_mul t

theorem constant (t : ℝ) : Rate (fun _ => t) 0 := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul t
  simpa only [← mul_div_assoc,mul_one,mul_zero] using h.mono_left
    (show U.toFilter ≤ atTop from Ultrafilter.of_le _)

theorem linear (x : ℝ) : Rate (fun n => ((n:ℝ)+1)*x) x := by
  unfold Rate
  have e : (fun n : ℕ => ((n:ℝ)+1)*x / ((n:ℝ)+1)) = (fun _ : ℕ => x) :=
    funext fun n => mul_div_cancel_left₀ _ (by positivity)
  rw [e]; exact tendsto_const_nhds

theorem bounded (lo : ∀ n, 0 ≤ f n) (hi : ∃ B, ∀ n, f n ≤ ((n:ℝ)+1)*B) :
    ∃ a, Rate f a := by
  obtain ⟨B,h⟩ := hi
  let v := fun n : ℕ => f n / ((n:ℝ)+1)
  have bound : ∀ n, v n ∈ Set.Icc 0 B := fun n =>
    ⟨div_nonneg (lo _) (by positivity), (div_le_iff₀' (by positivity)).mpr (h n)⟩
  have inc : (U.map v).toFilter ≤ 𝓟 (Set.Icc 0 B) := by
    change map v U.toFilter ≤ 𝓟 (Set.Icc 0 B)
    exact le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall bound))
  obtain ⟨a,_,p⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map v) inc
  exact ⟨a,p⟩

theorem cancel {w : ℝ} (hw : 0 ≤ w) (h : ∀ δ : ℝ, 0 < δ → a ≤ b+δ*w) : a ≤ b := by
  by_contra! gt
  have p : 0 < (a-b)/(w+1) := div_pos (sub_pos.mpr gt) (by linarith)
  have le := h _ p
  have eq := div_mul_cancel₀ (a-b) (by linarith : w+1 ≠ 0)
  linarith only [p,le,eq]

theorem close {d : ℕ → ℝ} {w : ℝ} (h : Rate f a) (k : Rate g b)
    (l : Rate d w) (nn : ∀ n, 0 ≤ d n)
    (err : ∀ δ : ℝ, 0 < δ → ∃ c, ∀ n, f n ≤ g n + (c + δ*d n)) :
    a ≤ b := by
  have nonneg := (constant 0).le l nn
  refine cancel nonneg ?_
  intro δ p
  obtain ⟨c,t⟩ := err δ p
  simpa only [zero_add] using h.le (k.plus ((constant c).plus (l.mul δ))) t

end Rate
end
end Bag
