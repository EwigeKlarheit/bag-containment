import Bag.Shannon
import Mathlib.Data.Fintype.Sigma

namespace Bag.Sample
open Finset Real
open scoped Classical
noncomputable section
variable {s t : Sample}

def pull (f : t.Ω → s.Ω) (a : s.Var) : t.Var :=
  Setoid.comap f (show Setoid s.Ω from a)

theorem pull_sup (f : t.Ω → s.Ω) (a b : s.Var) :
    pull f (a ⊔ b) = pull f a ⊔ pull f b := rfl
theorem pull_le (f : t.Ω → s.Ω) {a b : s.Var} (h : a ≤ b) : pull f a ≤ pull f b :=
  Var.le (fun q => Var.rel h q)

def Preserves (f : t.Ω → s.Ω) := ∀ g : s.Ω → ℝ, t.mean (fun i => g (f i)) = s.mean g
namespace Preserves
variable {f : t.Ω → s.Ω}
theorem mass (h : Preserves f) (a : s.Var) (i : t.Ω) :
    (pull f a).mass i = a.mass (f i) := by
  have eq := h (fun j => if a.same j (f i) then 1 else 0)
  simpa only [mean,Var.mass_iff,mul_ite,mul_one,mul_zero] using eq

theorem entropy (h : Preserves f) (a : s.Var) : H (pull f a) = H a := by
  rw [Var.height,Var.height]
  exact (t.mean_congr (fun i => congrArg (fun z => -log z) (h.mass a i))).trans (h (fun k => -log (a.mass k)))

theorem conditional (h : Preserves f) (a b : s.Var) :
    C (pull f a) (pull f b) = C a b := by
  rw [C,← pull_sup,h.entropy,h.entropy,C]

end Preserves

namespace Var
variable (m : s.Var)

def pair : Sample where
  Ω := Σ i, ↥(m.fiber i)
  p w := s.p w.1 / m.mass w.1 * s.p w.2.val
  pos w := mul_pos (div_pos (s.pos _) (m.mpos _)) (s.pos _)
  norm := by
    rw [Fintype.sum_sigma,← s.norm]
    refine sum_congr rfl fun i _ => ?_
    change (∑ j : ↥(m.fiber i), s.p i / m.mass i * s.p j.val) = s.p i
    rw [← mul_sum,sum_coe_sort]
    exact div_mul_cancel₀ _ (m.mpos i).ne'

def fst (x : m.pair.Ω) : s.Ω := x.1
def snd (x : m.pair.Ω) : s.Ω := x.2.val

theorem coupled (x : m.pair.Ω) : m.same (m.snd x) (m.fst x) := member.mp x.2.property

theorem integral (g : s.Ω → s.Ω → ℝ) :
    m.pair.mean (fun w => g (m.fst w) (m.snd w)) =
    ∑ i, s.p i / m.mass i * ∑ j ∈ m.fiber i, s.p j * g i j := by
  unfold mean
  change (∑ w : (Σ i, ↥(m.fiber i)), s.p w.1 / m.mass w.1 * s.p w.2.val * g w.1 w.2.val) = _
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_coe_sort (m.fiber i) (fun j => s.p j * g i j)]
  simp only [mul_sum,mul_assoc]

theorem law₁ : Preserves m.fst := by
  intro g
  rw [m.integral (fun i _ => g i)]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul,← mul_assoc]
  change s.p i / m.mass i * m.mass i * _ = _
  rw [div_mul_cancel₀ _ (m.mpos i).ne']

theorem law₂ : Preserves m.snd := by
  intro g
  rw [m.integral (fun _ j => g j)]
  simp only [fiber,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = ∑ i, (if m.same i j then s.p i else 0) / m.mass j * (s.p j * g j) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : m.same j i
      · rw [if_pos h,if_pos (sym h),mass_eq h]
      · rw [if_neg h,if_neg (fun v => h (sym v)),mul_zero,zero_div,zero_mul]
    _ = _ := by rw [← sum_mul,← sum_by,← mass_iff,div_self (m.mpos j).ne',one_mul]

def L (a : s.Var) := pull m.fst a
def R (a : s.Var) := pull m.snd a

theorem same_on {a : s.Var} (h : a ≤ m) : m.L a = m.R a := by
  apply le_antisymm <;> apply le <;> intro i j u
  · change a.same (m.fst i) (m.fst j)
    change a.same (m.snd i) (m.snd j) at u
    exact trans (sym (rel h (m.coupled i))) (trans u (rel h (m.coupled j)))
  · change a.same (m.snd i) (m.snd j)
    change a.same (m.fst i) (m.fst j) at u
    exact trans (rel h (m.coupled i)) (trans u (sym (rel h (m.coupled j))))

def full (s : Sample) := s.obs id
theorem full_le (a : s.Var) : a ≤ full s := by
  apply le; intro i j h
  have : i = j := h
  subst j; exact self _ _

theorem independent_mass (a : s.Var) (w : m.pair.Ω) :
    (m.R a ⊔ m.L (full s)).mass w =
    s.p (m.fst w) / m.mass (m.fst w) * (a ⊔ m).mass (m.snd w) := by
  let g := fun (i j : s.Ω) => if a.same j (m.snd w) ∧ i = m.fst w then (1:ℝ) else 0
  have eq : (m.R a ⊔ m.L (full s)).mass w =
      m.pair.mean (fun q => g (m.fst q) (m.snd q)) := by
    rw [mass_iff,mean]
    exact sum_congr rfl fun i _ => by
      have hh : (m.R a ⊔ m.L (full s)).same i w ↔ a.same (m.snd i) (m.snd w) ∧ m.fst i = m.fst w := Iff.rfl
      rw [hh]
      by_cases same' : a.same (m.snd i) (m.snd w) ∧ m.fst i = m.fst w <;> simp [g,same']
  rw [eq,m.integral g,sum_eq_single (m.fst w)]
  · congr 1
    rw [mass_iff,fiber,sum_filter]
    refine sum_congr rfl fun j _ => ?_
    have hh : m.same j (m.fst w) ↔ m.same j (m.snd w) :=
      ⟨fun v => trans v (sym (m.coupled w)),fun v => trans v (m.coupled w)⟩
    by_cases h : m.same j (m.snd w) <;> simp [g,hh,h]
  · intro i _ hi
    simp [g,hi]
  · simp

theorem independent (a : s.Var) : C (m.R a) (m.L (full s)) = C a m := by
  rw [given,given]
  refine (m.pair.mean_congr ?_).trans (m.law₂ (fun i => -log (a.prob m i)))
  intro w
  have small : (full s).mass (m.fst w) = s.p (m.fst w) := by simp [mass_iff,full]
  change -log _ = -log _
  rw [prob,m.independent_mass,show m.L (full s) = pull m.fst (full s) from rfl,m.law₁.mass,small,
    prob,mass_eq (m.coupled w)]
  have pp := (s.pos (m.fst w)).ne'
  congr 2
  field_simp

#print axioms independent
end Var
end
end Bag.Sample
