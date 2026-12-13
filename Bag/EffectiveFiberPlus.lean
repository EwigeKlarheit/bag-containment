import Bag.EffectiveMesh
import Bag.EffectiveFiberLocal

namespace Bag.Sample
open Real
noncomputable section
variable (s : Sample)

theorem logMean_const (n : ℕ) : s.logMean (fun _ => n) = log (n : ℝ) :=
  s.mean_const _

theorem logMean_pow (f : s.Ω → ℕ) (n : ℕ) :
    s.logMean (fun i => f i ^ n) = (n : ℝ) * s.logMean f := by
  simp only [logMean, Nat.cast_pow, log_pow, mean_scale]

theorem logMean_nonneg {f : s.Ω → ℕ} (hf : ∀ i, 0 < f i) : 0 ≤ s.logMean f := by
  rw [← s.mean_const 0]
  exact s.mean_mono fun i => log_nonneg (by exact_mod_cast hf i : 1 ≤ (f i : ℝ))

end
end Bag.Sample

namespace Bag.Effective.Mesh
open Finset Real Sample
open scoped Classical
noncomputable section

variable {I W D : Type} (b : Plan I W) (d : DB I D) {s : Sample} (y : s.Ω → Assign W D)

def atoms (i : I) := s.obs (fun j => (y j).2 (b.atom i))

variable [Fintype D]

/-- Read the coordinates attached to one fixed node z, even when the
    same coordinate occurs repeatedly. The empty product needs no pull. -/
theorem pull_bound (z : s.Ω → D) (l : List I)
    (hm : ∀ j, 0 < d.M (y j).1 (z j))
    (hg : ∀ j, 0 < (l.map (fun i => d.G (z j) ((y j).2 (b.atom i)))).prod) :
    (∀ j, 0 < pull d (y j).1 ^ l.length) ∧
    C (l.toFinset.sup (atoms b y)) (s.obs z) +
      s.logMean (fun j => (l.map (fun i => d.G (z j) ((y j).2 (b.atom i)))).prod) ≤
      s.logMean (fun j => pull d (y j).1 ^ l.length) := by
  induction l with
  | nil => simp [C]
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons] at hg
    have ha (j) := Nat.pos_of_mul_pos_right (hg j)
    have ht (j) := Nat.pos_of_mul_pos_left (hg j)
    obtain ⟨pos,bound⟩ := ih ht
    have pp (j) : 0 < pull d (y j).1 := by
      have h := (ha j).trans_le (single_le_sum (f := d.G (z j))
        (fun _ _ => Nat.zero_le _) (mem_univ ((y j).2 (b.atom i))))
      exact (Nat.mul_pos (hm j) h).trans_le (single_le_sum
        (f := fun x => d.M (y j).1 x * ∑ a, d.G x a) (fun _ _ => Nat.zero_le _) (mem_univ (z j)))
    have h := s.fiber_MG (fun j => (y j).1) z (fun j => (y j).2 (b.atom i)) d.M d.G hm ha
    have add : C (atoms b y i) (s.obs z) + s.logMean (fun j => d.G (z j) ((y j).2 (b.atom i)))
        ≤ s.logMean (fun j => pull d (y j).1) := by
      rw [C, atoms, sup_comm]
      exact (add_le_add_left (le_add_of_nonneg_right (s.logMean_nonneg hm)) _).trans h
    refine ⟨fun j => pow_pos (pp j) _, ?_⟩
    simp only [List.toFinset_cons,sup_insert,List.map_cons,List.prod_cons,List.length_cons,
      pow_succ']
    rw [s.logMean_mul _ _ ha ht, s.logMean_mul _ _ pp pos]
    exact (add_le_add_left (c_sub ..) _).trans
      ((add_add_add_comm ..).le.trans (add_le_add add bound))

/-- Positive branch: one unconditional copy pays for the node entropy.
    The repeated pull branches also pay for any error in decoding it. -/
theorem plus_bound (l : List I) (hm : ∀ j w, 0 < d.M (y j).1 ((y j).2 w))
    (hl : ∀ j, 0 < leaf b d (y j) l) :
    (∀ j, 0 < plus b d (y j).1 l) ∧
    H (l.toFinset.sup (atoms b y)) + (b.copies : ℝ) * s.logMean (fun j => leaf b d (y j) l) ≤
      s.logMean (fun j => plus b d (y j).1 l) := by
  let z (j : s.Ω) := (y j).2 (b.node l)
  let A := l.toFinset.sup (atoms b y)
  let p (j) := d.P l (z j)
  let g (j) := (l.map (fun i => d.G (z j) ((y j).2 (b.atom i)))).prod
  let Dp := ∑ x, d.P l x
  let U (j) := ∑ x, d.M (y j).1 x * d.P l x
  let V (j) := pull d (y j).1 ^ l.length
  have hp (j) : 0 < p j := Nat.pos_of_mul_pos_right (hl j)
  have hg (j) : 0 < g j := Nat.pos_of_mul_pos_left (hl j)
  have hM (j) : 0 < d.M (y j).1 (z j) := hm j _
  have hd : 0 < Dp := (s.log_total z (d.P l) hp).1
  have hu (j) : 0 < U j := (Nat.mul_pos (hM j) (hp j)).trans_le
    (single_le_sum (f := fun x => d.M (y j).1 x * d.P l x) (fun _ _ => Nat.zero_le _) (mem_univ (z j)))
  obtain ⟨hv, bound⟩ := pull_bound b d y z l hM hg
  have left (j) : 0 < Dp * U j ^ (b.copies - 1) := Nat.mul_pos hd (pow_pos (hu j) _)
  refine ⟨fun j => Nat.mul_pos (left j) (pow_pos (hv j) _), ?_⟩
  change H A + (b.copies : ℝ) * s.logMean (fun j => p j * g j) ≤
      s.logMean (fun j => Dp * U j ^ (b.copies - 1) * V j ^ b.copies)
  rw [s.logMean_mul p g hp hg, s.logMean_mul _ _ left (fun j => pow_pos (hv j) _),
      s.logMean_mul (fun _ => Dp) _ (fun _ => hd) (fun j => pow_pos (hu j) _),
      logMean_const, logMean_pow, logMean_pow, Nat.cast_sub b.one, Nat.cast_one]
  have e : H (s.obs z) + s.logMean p ≤ log (Dp : ℝ) := s.weight_bound z (d.P l) hp
  have f : s.logMean p ≤ s.logMean U :=
    s.fiber_MP (fun j => (y j).1) z d.M (d.P l) hM hp
  change C A (s.obs z) + s.logMean g ≤ s.logMean V at bound
  have k : 1 ≤ (b.copies : ℝ) := by exact_mod_cast b.one
  have le : H A ≤ C A (s.obs z) + H (s.obs z) := by
    rw [C, sub_add_cancel]; exact Info.mono le_sup_left
  linarith only [le, e, mul_le_mul_of_nonneg_left f (sub_nonneg.mpr k),
    mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg b.copies),
    le_mul_of_one_le_left (c0 A (s.obs z)) k]

#print axioms Sample.logMean_const
#print axioms Sample.logMean_pow
#print axioms Sample.logMean_nonneg
#print axioms pull_bound
#print axioms plus_bound
end
end Bag.Effective.Mesh
