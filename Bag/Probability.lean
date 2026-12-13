import Bag.Core
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp

/- Finite probability spaces with their zero-weight outcomes omitted.
   A variable is the partition of the sample space that it induces. -/
namespace Bag
open Finset Real
open scoped Classical
noncomputable section

structure Sample where
  Ω : Type
  [fin : Fintype Ω]
  p : Ω → ℝ
  pos : ∀ i, 0 < p i
  norm : ∑ i, p i = 1

attribute [instance] Sample.fin

namespace Sample
variable {s : Sample}

theorem sum_by {ι : Type*} (f : ι → ℝ) (S : Finset ι) (d : ℝ) :
    (∑ i ∈ S, f i) / d = ∑ i ∈ S, f i / d := by
  simp only [div_eq_mul_inv,sum_mul]

def Var (s : Sample) := OrderDual (Setoid s.Ω)
instance : CompleteLattice s.Var := inferInstanceAs (CompleteLattice (OrderDual (Setoid s.Ω)))

namespace Var
def same (a : s.Var) (i j : s.Ω) := (show Setoid s.Ω from a).r i j
@[simp] theorem self (a : s.Var) (i : s.Ω) : a.same i i :=
  (show Setoid s.Ω from a).iseqv.refl i
theorem sym {a : s.Var} {i j} (h : a.same i j) : a.same j i :=
  (show Setoid s.Ω from a).iseqv.symm h
theorem trans {a : s.Var} {i j k} (h : a.same i j) (g : a.same j k) : a.same i k :=
  (show Setoid s.Ω from a).iseqv.trans h g
theorem rel {a b : s.Var} (h : a ≤ b) {i j} (g : b.same i j) : a.same i j := h g
theorem le {a b : s.Var} (h : ∀ {i j}, b.same i j → a.same i j) : a ≤ b := fun _ _ q => h q

@[simp] theorem joint {a b : s.Var} {i j} : (a ⊔ b).same i j ↔ a.same i j ∧ b.same i j := Iff.rfl
@[simp] theorem empty {i j : s.Ω} : (⊥:s.Var).same i j := trivial

def fiber (a : s.Var) (i : s.Ω) := univ.filter (fun j => a.same j i)
@[simp] theorem member {a : s.Var} {i j} : j ∈ a.fiber i ↔ a.same j i := by simp [fiber]
def mass (a : s.Var) (i : s.Ω) := ∑ j ∈ a.fiber i, s.p j

theorem mpos (a : s.Var) (i : s.Ω) : 0 < a.mass i :=
  sum_pos (fun j _ => s.pos j) ⟨i,member.mpr (a.self i)⟩

theorem mant {a b : s.Var} (h : a ≤ b) (i : s.Ω) : b.mass i ≤ a.mass i :=
  sum_le_sum_of_subset_of_nonneg
    (fun _ v => member.mpr (rel h (member.mp v))) (fun k _ _ => (s.pos k).le)

theorem mass_eq {a : s.Var} {i j : s.Ω} (h : a.same i j) : a.mass i = a.mass j := by
  have e : a.fiber i = a.fiber j := by
    ext k; rw [member,member]; exact ⟨fun v => trans v h,fun v => trans v (sym h)⟩
  rw [mass,e,mass]

theorem mass_iff (a : s.Var) (i : s.Ω) :
    a.mass i = ∑ j, if a.same j i then s.p j else 0 := sum_filter ..

theorem mass_bot (i : s.Ω) : (⊥:s.Var).mass i = 1 := by simp [mass_iff,s.norm]

def ent (a : s.Var) := ∑ i, s.p i * (-log (a.mass i))

theorem bound (a : s.Var) (S : Finset s.Ω) (same : ∀ i ∈ S, ∀ j ∈ S, a.same i j) :
    ∑ i ∈ S, s.p i / a.mass i ≤ 1 := by
  rcases S.eq_empty_or_nonempty with h|⟨j,hj⟩
  · simp [h]
  calc
    _ = ∑ i ∈ S, s.p i / a.mass j :=
      sum_congr rfl (fun i hi => by rw [mass_eq (same i hi j hj)])
    _ ≤ 1 := by
      rw [← sum_by,div_le_one (a.mpos j)]
      exact sum_le_sum_of_subset_of_nonneg
        (fun i hi => member.mpr (same i hi j hj)) (fun k _ _ => (s.pos k).le)

theorem gibbs (a : s.Var) (q : s.Ω → ℝ) (pos : ∀ i, 0 < q i)
    (norm : ∑ i, s.p i / a.mass i * q i ≤ 1) :
    a.ent ≤ ∑ i, s.p i * (-log (q i)) := by
  have one (i : s.Ω) :
      s.p i * (-log (a.mass i)) - s.p i * (-log (q i)) ≤
        s.p i / a.mass i * q i - s.p i := by
    have gt := a.mpos i
    have r := log_le_sub_one_of_pos (div_pos (pos i) gt)
    rw [log_div (pos i).ne' gt.ne'] at r
    have w := mul_le_mul_of_nonneg_left r (s.pos i).le
    rw [show s.p i / a.mass i * q i = s.p i * (q i / a.mass i) by ring]
    linarith only [w]
  have p := sum_le_sum (s:=univ) (fun i _ => one i)
  rw [sum_sub_distrib,sum_sub_distrib,s.norm] at p
  exact sub_nonpos.mp (p.trans (sub_nonpos.mpr norm))

end Var

def obs (s : Sample) {β : Type*} (f : s.Ω → β) : s.Var := Setoid.ker f
@[simp] theorem observed {β : Type*} {f : s.Ω → β} {i j} :
    (s.obs f).same i j ↔ f i = f j := Iff.rfl

def mean (s : Sample) (f : s.Ω → ℝ) := ∑ i, s.p i * f i
theorem mean_const (s : Sample) (r : ℝ) : s.mean (fun _ => r) = r := by
  rw [mean,← sum_mul,s.norm,one_mul]
theorem mean_add (s : Sample) (f g : s.Ω → ℝ) :
    s.mean (fun i => f i + g i) = s.mean f + s.mean g := by
  simp only [mean,mul_add,sum_add_distrib]
theorem mean_sub (s : Sample) (f g : s.Ω → ℝ) :
    s.mean (fun i => f i - g i) = s.mean f - s.mean g := by
  simp only [mean,mul_sub,sum_sub_distrib]
theorem mean_mono (s : Sample) {f g : s.Ω → ℝ} (h : ∀ i, f i ≤ g i) : s.mean f ≤ s.mean g :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (s.pos i).le)
theorem mean_congr (s : Sample) {f g : s.Ω → ℝ} (h : ∀ i, f i = g i) : s.mean f = s.mean g :=
  congrArg s.mean (funext h)

end Sample
end
end Bag
