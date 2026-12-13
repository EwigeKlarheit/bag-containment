import Bag.EffectiveMeshSpace

/- Encode a label i by 2i copies of one atom and one copy of another.
   On a cell labelled j the exponent is m + i² - (i-j)². The gap
   absorbs *all* off-label fibres by choosing a large enough base. -/
namespace Bag.Effective.Mesh.Grid
open Finset
open scoped Classical
noncomputable section

variable {I W D : Type} (b : Plan I W) [Fintype W] (A : ℕ)

def idx (b : Plan I W) (l : List I) := b.names.tag (b.node l)
def topSq := ∑ w, b.names.tag w ^ 2
def up (w : W) := A ^ b.names.tag w
def down (w : W) := A ^ (topSq b - b.names.tag w ^ 2)
def coeff (l : List I) (w : W) := up b A w ^ (2 * idx b l) * down b A w
def peak (l : List I) := A ^ (topSq b + idx b l ^ 2)

theorem topSq_le (w : W) : b.names.tag w ^ 2 ≤ topSq b :=
  single_le_sum (f:= fun z => b.names.tag z ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ w)

theorem coeff_eq (l : List I) : coeff b A l (b.node l) = peak b A l := by
  unfold coeff up down peak idx
  rw [←pow_mul,←pow_add]
  congr 1
  have := topSq_le b (b.node l)
  rw [show ∀ n : ℕ, n * (2*n) = 2*n^2 from fun n => by ring]
  omega

theorem off {l : List I} {w : W} (ha : 0 < A) (h : w ≠ b.node l) :
    A * coeff b A l w ≤ peak b A l := by
  have ne : b.names.tag w ≠ idx b l := fun e => h (b.names.inj e)
  have lower := topSq_le b w
  have gap : 1 + b.names.tag w * (2 * idx b l) ≤ idx b l ^ 2 + b.names.tag w ^ 2 := by
    rcases lt_or_gt_of_ne ne with h | h
    · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show b.names.tag w + 1 ≤ idx b l from h)
      rw [hu]; nlinarith
    · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show idx b l + 1 ≤ b.names.tag w from h)
      rw [hu]; nlinarith
  unfold coeff up down peak
  rw [←pow_mul,←pow_add,←pow_succ']
  exact Nat.pow_le_pow_right ha (by omega)

theorem coeff_le (ha : 0 < A) (l : List I) (w : W) :
    coeff b A l w ≤ peak b A l := by
  by_cases e : w = b.node l
  · rw [e,coeff_eq]
  · exact (Nat.le_mul_of_pos_left _ ha).trans (off b A ha e)

theorem concentrate {f g : W → ℕ} (w : W) (P : ℕ) (ha : 0 < A)
    (hf : ∑ z, f z ≤ A) (hw : g w = P) (hp : 0 < f w)
    (hg : ∀ z, z ≠ w → A * g z ≤ P) :
    ∑ z, g z * f z ≤ 2 * P * f w := by
  apply le_of_mul_le_mul_left _ ha
  rw [mul_sum]
  calc
    _ ≤ ∑ z, ((if w = z then A * (P * f z) else 0) + P * f z) := by
      refine sum_le_sum fun z _ => ?_
      by_cases e : w = z
      · rw [← e,hw,if_pos rfl]
        exact Nat.le_add_right _ _
      · rw [if_neg e,zero_add,←mul_assoc]
        exact Nat.mul_le_mul_right _ (hg z (Ne.symm e))
    _ = A * (P * f w) + P * ∑ z, f z := by rw [sum_add_distrib,Fintype.sum_ite_eq,←mul_sum]
    _ ≤ A * (P * f w) + P * (A * f w) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (hf.trans (Nat.le_mul_of_pos_right _ hp))) _
    _ = _ := by ring

#print axioms coeff_eq
#print axioms concentrate
end
end Bag.Effective.Mesh.Grid
