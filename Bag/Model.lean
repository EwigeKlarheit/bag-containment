import Bag.Rates
namespace Bag
noncomputable section
open Sample Finset

abbrev Bundle := Finset ℕ

/-- Conditioning on an arbitrary existing variable is allowed. No infinite
    probability space is involved at any stage. -/
structure Model where
  s : Sample
  x : ℕ → s.Var
  t : s.Var

namespace Model
variable (p : Model)

def join (A : Bundle) := A.sup p.x
def cost (A : Bundle) := C (p.join A) p.t
def cond (A B : Bundle) := p.cost (A ∪ B) - p.cost B

theorem cond_eq (A B : Bundle) : p.cond A B = C (p.join A) (p.join B ⊔ p.t) := by
  simp only [cond,cost,join,sup_union,C,sup_assoc]; ring

theorem cost0 (A : Bundle) : 0 ≤ p.cost A := c0 _ _
theorem cond0 (A B : Bundle) : 0 ≤ p.cond A B := by rw [cond_eq]; exact c0 _ _
theorem cond_le (A B : Bundle) : p.cond A B ≤ p.cost A := by
  rw [cond_eq]; exact c_ant le_sup_right

theorem cost_mono {A B : Bundle} (h : A ⊆ B) : p.cost A ≤ p.cost B :=
  c_mono (Finset.sup_mono h)

theorem cost_empty : p.cost ∅ = 0 := by simp [cost,join,C]

theorem cost_sub (A B T : Bundle) :
    p.cost (A ∪ B ∪ T) + p.cost T ≤ p.cost (A ∪ T) + p.cost (B ∪ T) := by
  simp only [cost,join,sup_union,C,sup_assoc]
  have h := Info.sub (A.sup p.x) (B.sup p.x) (T.sup p.x ⊔ p.t)
  rw [sup_assoc] at h
  linarith only [h]

variable (i : ℕ) (M Z : Bundle)
def side (M : Bundle) := p.join M ⊔ p.t

def extend : Model where
  s := (p.side M).pair
  x j := if j = i then (p.side M).R (p.join Z) else (p.side M).L (p.x j)
  t := (p.side M).L p.t ⊔ (p.join Z).noise (p.side M)

theorem kept {A : Bundle} (h : i ∉ A) :
    (p.extend i M Z).join A = (p.side M).L (p.join A) := by
  induction A using Finset.induction with
  | empty => simp only [join,Finset.sup_empty]; rfl
  | insert j A _ ih =>
    simp only [mem_insert,not_or] at h
    simp only [join,sup_insert]
    have eq : (p.extend i M Z).x j = (p.side M).L (p.x j) := if_neg (Ne.symm h.1)
    rw [eq]
    exact congrArg (fun w => (p.side M).L (p.x j) ⊔ w) (ih h.2)

theorem old {A : Bundle} (h : i ∉ A) {δ : ℝ} (d : 0 < δ) :
    p.cost A - (p.join Z).slack (p.side M) δ ≤ (p.extend i M Z).cost A ∧
    (p.extend i M Z).cost A ≤ p.cost A := by
  unfold cost
  rw [p.kept i M Z h]
  exact (p.join Z).preserved (p.side M) (p.join A) p.t d

theorem fresh {A : Bundle} (h : i ∉ A) :
    (p.extend i M Z).cond {i} A =
    C ((p.side M).R (p.join Z)) ((p.side M).L (p.side A) ⊔ (p.join Z).noise (p.side M)) := by
  rw [cond_eq,p.kept i M Z h]
  have eq : (p.extend i M Z).join {i} = (p.side M).R (p.join Z) := by
    rw [join,sup_singleton]
    exact if_pos rfl
  rw [eq]
  change C _ ((p.side M).L (p.join A) ⊔
    ((p.side M).L p.t ⊔ (p.join Z).noise (p.side M))) = _
  rw [← sup_assoc]; rfl

theorem side_mono {A : Bundle} (h : A ⊆ M) : p.side A ≤ p.side M :=
  sup_le_sup (Finset.sup_mono h) le_rfl

theorem created {A : Bundle} (h : i ∉ A) (u : A ⊆ M) {δ : ℝ} (d : 0 < δ) :
    p.cond Z A - p.cond Z M - (p.join Z).slack (p.side M) δ ≤ (p.extend i M Z).cond {i} A ∧
    (p.extend i M Z).cond {i} A ≤ p.cond Z A - p.cond Z M + (p.join Z).slack (p.side M) δ := by
  rw [p.fresh i M Z h,p.cond_eq,p.cond_eq]
  exact (p.join Z).contraction (p.side M) (p.side A) (p.side_mono M u) d

theorem still_bounded (A : Bundle) : (p.extend i M Z).cost A ≤ p.cost A + p.cost Z := by
  let q := p.extend i M Z
  have low : q.cost (A.erase i) ≤ p.cost A :=
    (p.old i M Z (notMem_erase _ _) (by norm_num : (0:ℝ) < 1)).2.trans (p.cost_mono (erase_subset ..))
  have small : q.cost {i} ≤ p.cost Z := by
    have h := p.fresh i M Z (A:=∅) (by simp)
    rw [cond,union_empty,cost_empty,sub_zero] at h
    apply le_trans h.le
    have eq : p.side ∅ = p.t := by simp [side,join]
    rw [eq]
    exact (p.join Z).contracted_bound _ _ le_sup_right
  by_cases ha : i ∈ A
  · have eq : q.cost A = q.cond {i} (A.erase i) + q.cost (A.erase i) := by
      simp [cond,insert_erase ha]
    change q.cost A ≤ _
    rw [eq,add_comm]
    exact add_le_add low ((q.cond_le ..).trans small)
  exact (p.old i M Z ha (by norm_num : (0:ℝ) < 1)).2.trans (le_add_of_nonneg_right (p.cost0 Z))
end Model
end
end Bag
