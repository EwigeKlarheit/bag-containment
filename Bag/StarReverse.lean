import Bag.Star

/- A flat variable need not live on a uniform source. Its support can still
   be integrated exactly by multiplying its law by the exponential of H. -/
namespace Bag
open Sample Finset Real
open scoped Classical
noncomputable section

namespace Sample.Var
variable {s : Sample} {a : s.Var}

theorem Flat.probability (h : a.Flat) (i : s.Ω) : a.mass i = exp (-H a) := by
  have value : H a = -log (a.mass i) := by
    rw [height]
    exact (s.mean_congr (fun j => congrArg (fun z => -log z) (h j i))).trans (s.mean_const _)
  rw [value,neg_neg,exp_log (a.mpos i)]

theorem rep_iff {i j : s.Ω} : a.rep i = a.rep j ↔ a.same i j := by
  refine ⟨fun e => ?_,rep_eq⟩
  have r := a.represents i
  rw [e] at r
  exact trans (sym r) (a.represents j)
end Sample.Var

namespace Form
variable {s : Sample} {Y I : Type}

/-- The support indicator has values in the natural numbers. -/
def hit (f : s.Ω → Y) (y : Y) : ℕ := if ∃ i, f i = y then 1 else 0

theorem hit_self (f : s.Ω → Y) (i : s.Ω) : hit f (f i) = 1 :=
  if_pos ⟨i,rfl⟩

theorem hit_le (f : s.Ω → Y) (y : Y) : hit f y ≤ 1 := by
  unfold hit
  split <;> simp

theorem hit_eq (f : s.Ω → Y) (flat : (s.obs f).Flat) (y : Y) :
    (hit f y : ℝ) = exp (H (s.obs f)) * ∑ j, if f j = y then s.p j else 0 := by
  by_cases h : ∃ i, f i = y
  · obtain ⟨i,rfl⟩ := h
    have e : (∑ j, if f j = f i then s.p j else 0) = (s.obs f).mass i := by
      simp only [Var.mass_iff,observed]
    rw [hit_self,Nat.cast_one,e,flat.probability,exp_neg,mul_inv_cancel₀ (exp_pos _).ne']
  · push Not at h
    simp [hit,h]

/-- Exact support counting from the original, possibly nonuniform, measure. -/
theorem hit_sum [Fintype Y] (f : s.Ω → Y) (flat : (s.obs f).Flat) (g : Y → ℝ) :
    (∑ y, (hit f y : ℝ) * g y) = exp (H (s.obs f)) * s.mean (fun i => g (f i)) := by
  calc
    _ = ∑ y, exp (H (s.obs f)) * ∑ j, if f j = y then s.p j * g y else 0 := by
      refine sum_congr rfl fun y _ => ?_
      rw [hit_eq f flat,mul_assoc,sum_mul]
      simp only [ite_mul,zero_mul]
    _ = _ := by rw [← mul_sum,sum_comm]; simp [mean]

variable (x : I → s.Var)

/-- Representatives of the coordinate partitions serve as database values. -/
def row (i : s.Ω) : I → s.Ω := fun k => (x k).rep i

theorem same_sup (S : Finset I) (i j : s.Ω) :
    (S.sup x).same i j ↔ ∀ k ∈ S, (x k).same i j := by
  induction S using Finset.induction with
  | empty => simp
  | insert k S _ ih => simp [ih]

theorem restrict_iff (S : Finset I) (i j : s.Ω) :
    restrict S (row x i) = restrict S (row x j) ↔ (S.sup x).same i j := by
  rw [same_sup]
  exact ⟨fun h k hk => Var.rep_iff.mp (congrFun h ⟨k,hk⟩),
    fun h => funext (fun k => Var.rep_iff.mpr (h k k.property))⟩

theorem obs_restrict (S : Finset I) :
    s.obs (fun i => restrict S (row x i)) = S.sup x :=
  le_antisymm (Var.le (fun h => (restrict_iff x S _ _).mpr h))
    (Var.le (fun h => (restrict_iff x S _ _).mp h))

def supportDB : DB I s.Ω where
  A := hit (row x)
  B S := hit (fun i => restrict S (row x i))

theorem support_set : (supportDB x).IsSet :=
  ⟨hit_le _,fun _ => hit_le _⟩

theorem weight_support (F : Form I) (y : I → s.Ω) :
    F.weight (supportDB x) y = hit (row x) y := by
  by_cases h : ∃ i, row x i = y
  · obtain ⟨i,rfl⟩ := h
    have ok (S : Finset I) : (supportDB x).B S (restrict S (row x i)) = 1 :=
      hit_self _ i
    simp only [weight,ok,List.prod_map_one,mul_one]; rfl
  · simp [weight,supportDB,hit,h]

theorem size_support (flat : Uniform x) (S : Finset I) :
    ((supportDB x).size S : ℝ) = exp (H (S.sup x)) := by
  have h := hit_sum (fun i => restrict S (row x i)) (by rw [obs_restrict]; exact flat S)
    (fun _ => 1)
  rw [obs_restrict,mean_const,mul_one] at h
  simpa only [DB.size,supportDB,Nat.cast_sum,mul_one] using h

variable [Fintype I]

theorem obs_row : s.obs (row x) = univ.sup x := by
  apply le_antisymm <;> apply Var.le <;> intro i j h
  · rw [same_sup] at h
    exact funext (fun k => Var.rep_iff.mpr (h k (mem_univ _)))
  · rw [same_sup]
    exact fun k _ => Var.rep_iff.mp (congrFun (show row x i = row x j from h) k)

theorem row_sum (flat : Uniform x) (g : (I → s.Ω) → ℝ) :
    (∑ y, (hit (row x) y : ℝ) * g y) =
      exp (H (univ.sup x)) * s.mean (fun i => g (row x i)) := by
  rw [hit_sum _ (by rw [obs_row]; exact flat _),obs_row]

theorem degree_support (flat : Uniform x) (S : Finset I) (i : s.Ω) :
    ((supportDB x).degree S (row x i) : ℝ) = exp (H (univ.sup x) - H (S.sup x)) := by
  let g := fun y => if restrict S y = restrict S (row x i) then (1:ℝ) else 0
  have m : s.mean (fun j => g (row x j)) = (S.sup x).mass i := by
    simp only [mean,g,restrict_iff,mul_ite,mul_one,mul_zero,Var.mass_iff]
  calc
    _ = ∑ y, (hit (row x) y : ℝ) * g y := by
      rw [DB.degree,Nat.cast_sum]
      refine sum_congr rfl (fun y _ => ?_)
      simp only [supportDB,g,Nat.cast_ite,Nat.cast_zero,mul_ite,mul_zero,mul_one]
    _ = _ := by rw [row_sum x flat,m,(flat S).probability,← exp_add,sub_eq_add_neg]

#print axioms hit_sum
#print axioms degree_support
end Form
end
end Bag
