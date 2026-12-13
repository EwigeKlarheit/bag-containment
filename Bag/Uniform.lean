import Bag.Shannon

/- Flat observations of a finite uniform source. The mass formula holds
   pointwise, including when the observation is constant. -/
namespace Bag.Sample
open Finset Real
open scoped Classical
noncomputable section

/-- A partition is flat when all its nonempty cells have equal probability. -/
def Var.Flat {s : Sample} (a : s.Var) := ∀ i j, a.mass i = a.mass j

/-- Uniform probability on a nonempty finite set. -/
abbrev uniform (X : Type) [Fintype X] [Nonempty X] : Sample where
  Ω := X
  p _ := (Fintype.card X : ℝ)⁻¹
  pos _ := by positivity
  norm := by
    have h : (Fintype.card X : ℝ) ≠ 0 := by positivity
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ h]

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem Var.mass_of_flat {s : Sample} {f : s.Ω → Y}
    (onto : Function.Surjective f) (flat : (s.obs f).Flat) (i : s.Ω) :
    (s.obs f).mass i = (Fintype.card Y : ℝ)⁻¹ := by
  have part : (Fintype.card Y : ℝ) * (s.obs f).mass i = 1 := by
    rw [← nsmul_eq_mul,← card_univ,← sum_const,← s.norm,← sum_fiberwise univ f]
    apply sum_congr rfl
    intro y _
    obtain ⟨j,rfl⟩ := onto y
    rw [flat i j,Var.mass_iff,sum_filter]
    exact sum_congr rfl (fun k _ => by simp only [observed])
  exact eq_inv_of_mul_eq_one_right part

theorem Var.height_of_flat {s : Sample} {f : s.Ω → Y}
    (onto : Function.Surjective f) (flat : (s.obs f).Flat) :
    H (s.obs f) = log (Fintype.card Y : ℝ) := by
  rw [height]
  simp only [mass_of_flat onto flat,log_inv,neg_neg,mean_const]

omit [Fintype Y] in
/-- A homomorphic image of the uniform source is uniform on its support.
    Translation by `j-i` gives an explicit bijection of the two cells. -/
theorem flat_hom [AddCommGroup X] [AddCommGroup Y] {f : X → Y}
    (add : ∀ x y, f (x + y) = f x + f y) : ((uniform X).obs f).Flat := by
  intro i j
  let d : X := (j : X) - i
  have shift : f j = f i + f d := by
    rw [← add]
    exact congrArg f (show (j : X) = i + d by simp [d])
  unfold Var.mass
  refine sum_bij (fun x _ => (x : X) + d) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    rw [Var.member,observed] at hx ⊢
    rw [add,hx,shift]
  · intro x _ y _ h
    exact add_right_cancel h
  · intro y hy
    refine ⟨(y : X) - d,?_,sub_add_cancel _ _⟩
    rw [Var.member,observed] at hy ⊢
    apply add_right_cancel (b := f d)
    rw [← add,sub_add_cancel,← shift,hy]

#print axioms flat_hom
#print axioms Var.height_of_flat
end
end Bag.Sample
