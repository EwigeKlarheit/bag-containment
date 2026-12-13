import Bag.Run
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod

namespace Bag
open Finset

/-- A nonnegative linear charge, together with its componentwise bound.
    The sum is used by the output inequality. -/
structure Charge where
  val : ℝ
  nonneg : 0 ≤ val
  Spec : ℝ → Prop
  sound : ∀ {e}, val ≤ e → Spec e
  exact0 : Spec 0 → val = 0

namespace Charge

def atom (x : ℝ) (nx : 0 ≤ x) : Charge :=
  ⟨x,nx,fun e => x ≤ e,fun h => h,fun h => le_antisymm h nx⟩

def none : Charge :=
  ⟨0,le_rfl,fun _ => True,fun _ => trivial,fun _ => rfl⟩

def plus (a b : Charge) : Charge :=
  ⟨a.val+b.val,add_nonneg a.nonneg b.nonneg,fun e => a.Spec e ∧ b.Spec e,
    fun h => ⟨a.sound ((le_add_of_nonneg_right b.nonneg).trans h),
      b.sound ((le_add_of_nonneg_left a.nonneg).trans h)⟩,
    fun h => by rw [a.exact0 h.1,b.exact0 h.2,add_zero]⟩

infixr:63 " ⊞ " => plus

def all {σ : Type*} [Fintype σ] (f : σ → Charge) : Charge where
  val := ∑ x, (f x).val
  nonneg := sum_nonneg (fun x _ => (f x).nonneg)
  Spec e := ∀ x, (f x).Spec e
  sound h x := (f x).sound ((single_le_sum (f:=fun i => (f i).val)
      (fun i _ => (f i).nonneg) (mem_univ x)).trans h)
  exact0 h := sum_eq_zero (fun x _ => (f x).exact0 (h x))

def when' (p : Prop) [Decidable p] (c : Charge) : Charge where
  val := if p then c.val else 0
  nonneg := by split <;> [exact c.nonneg; exact le_rfl]
  Spec e := p → c.Spec e
  sound h hp := c.sound (by simpa only [if_pos hp] using h)
  exact0 h := by split <;> [exact c.exact0 (h ‹p›); rfl]

def pairs (f : Ix → Ix → Charge) :=
  all fun i => all fun j => when' (i≠j) (f i j)

def triples (f : Ix → Ix → Ix → Charge) :=
  all fun i => all fun j => all fun k =>
    when' (i≠j) (when' (i≠k) (when' (j≠k) (f i j k)))

def quads (f : Ix → Ix → Ix → Ix → Charge) :=
  all fun i => all fun h => all fun l => all fun j =>
    when' (i≠h) (when' (i≠l) (when' (i≠j)
      (when' (h≠l) (when' (h≠j) (when' (l≠j) (f i h l j))))))

theorem cap {σ : Type*} [Fintype σ] (f : σ → Charge) (k : ℝ) (h : ∀ i, (f i).val ≤ k) :
    (all f).val ≤ (Fintype.card σ:ℝ) * k := by
  change ∑ i, (f i).val ≤ _
  simpa using sum_le_sum (s:=univ) (fun i _ => h i)

theorem cap2 (f : Ix → Ix → Charge) (k : ℝ) (hk : 0 ≤ k) (h : ∀ i j, i ≠ j → (f i j).val ≤ k) :
    (pairs f).val ≤ 64*k := by
  have step (i : Ix) : (all fun j => when' (i≠j) (f i j)).val ≤ (Fintype.card Ix:ℝ)*k := by
    apply cap
    intro j
    change (if i≠j then (f i j).val else 0) ≤ k
    split
    · exact h i j (by assumption)
    · exact hk
  have main := cap (fun i => all fun j => when' (i≠j) (f i j)) _ step
  have r : (Fintype.card Ix:ℝ) * ((Fintype.card Ix:ℝ)*k) = 64*k := by
    simp [Ix]; ring
  exact main.trans_eq r

variable {α : Type*} [SemilatticeSup α] [OrderBot α] [Info α]
def cond (x y : α) := atom _ (c0 x y)
def mi (x y : α) := atom _ (i0 x y)
def cm (x y z : α) := atom _ (j0 x y z)

theorem sub_sum (x : Ix → α) (t : Finset Ix) : H (t.sup x) ≤ ∑ i ∈ t, H (x i) := by
  induction t using Finset.induction with
  | empty => simp [Info.zero]
  | insert i t hi ih =>
    rw [sum_insert hi,sup_insert]
    exact (subadd _ _).trans (add_le_add le_rfl ih)

def tc (x : Ix → α) := atom _ (sub_nonneg.mpr (sub_sum x univ))
def other (x : Ix → α) (i : Ix) := (univ.erase i).sup x

omit [Info α] in
theorem apart (x : Ix → α) {i j} (ne : i ≠ j) : x i ≤ other x j :=
  le_sup (mem_erase.mpr ⟨ne,mem_univ i⟩)

theorem tc_bound (x : Ix → α) (i : Ix) : I (x i) (other x i) ≤ (tc x).val := by
  have id : x i ⊔ other x i = univ.sup x := by
    rw [other,← Finset.sup_insert, Finset.insert_erase (mem_univ i)]
  unfold I
  rw [id]
  change _ ≤ ∑ i, H (x i) - H (univ.sup x)
  rw [← add_sum_erase _ _ (mem_univ i)]
  exact sub_le_sub (add_le_add le_rfl (sub_sum x (univ.erase i))) le_rfl

end Charge
end Bag
