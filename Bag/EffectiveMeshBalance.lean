import Bag.EffectiveMeshBase

/- Add per-occurrence branch estimates without identifying repeated terms. -/
namespace Bag.Effective.Mesh
open Sample Finset Real
open scoped Classical
noncomputable section

variable {A I W D : Type} {s : Sample}

theorem balance (l : List A) (f g : s.Ω → A → ℕ) (p q : A → ℝ) (c : ℕ)
    (pos : ∀ i a, a ∈ l → 0 < f i a)
    (h : ∀ a ∈ l, (∀ i, 0 < g i a) ∧
      p a - q a + c * s.logMean (fun i => f i a) ≤ s.logMean (fun i => g i a)) :
    (∀ i, 0 < (l.map (g i)).prod) ∧
    (l.map p).sum - (l.map q).sum + c * s.logMean (fun i => (l.map (f i)).prod)
      ≤ s.logMean (fun i => (l.map (g i)).prod) := by
  induction l with
  | nil => simp [logMean,mean_const]
  | cons a l ih =>
    obtain ⟨p0,h0⟩ := h a (List.mem_cons_self ..)
    obtain ⟨p1,h1⟩ := ih (fun i j m => pos i j (List.mem_cons_of_mem _ m))
      (fun j m => h j (List.mem_cons_of_mem _ m))
    have u (i) : 0 < f i a := pos i _ (List.mem_cons_self ..)
    have v (i) : 0 < (l.map (f i)).prod := by
      apply List.prod_pos
      intro z hz
      obtain ⟨j,m,rfl⟩ := List.mem_map.mp hz
      exact pos i j (List.mem_cons_of_mem _ m)
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    refine ⟨fun i => Nat.mul_pos (p0 i) (p1 i),?_⟩
    rw [s.logMean_mul _ _ u v,s.logMean_mul _ _ p0 p1]
    linarith only [h0,h1]

variable (b : Plan I W) (d : DB I D) [Fintype D]

def main (r : D) := d.T r * pick d r ^ b.names.seq.length

theorem as_product (r : D) :
    roots b d r = (main b d r)^b.copies * (b.pos.map (plus b d r)).prod *
      (b.neg.map (minus b d r)).prod := by rw [roots,main,mul_pow]

theorem center_bound [Fintype W] (y : s.Ω → Assign W D) (hy : Function.Injective y)
    (h : ∀ i, 0 < row b d (y i)) :
    (∀ i, 0 < (main b d (y i).1)^b.copies) ∧
    (b.copies:ℝ) * (s.rowEntropy - H (s.obs fun j => (y j).1) +
        s.logMean (fun i => base b d (y i).1 (y i).2)) ≤
      s.logMean (fun i => (main b d (y i).1)^b.copies) := by
  obtain ⟨v,a⟩ := base_bound b d y hy h
  refine ⟨fun i => pow_pos (v i) _,?_⟩
  simp only [main,logMean,Nat.cast_pow,log_pow,mean_scale]
  exact mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)

#print axioms balance
#print axioms center_bound
end
end Bag.Effective.Mesh
