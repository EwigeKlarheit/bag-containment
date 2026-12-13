import Bag.Model
namespace Bag
noncomputable section
open Sample Finset Real

structure RateModel where
  p : ℕ → Model
  bound : ∀ A, ∃ B : ℝ, ∀ n, (p n).cost A ≤ ((n:ℝ)+1)*B

namespace RateModel
variable (d : RateModel)
def h (A : Bundle) := Classical.choose (Rate.bounded (fun n => (d.p n).cost0 A) (d.bound A))
theorem limit (A : Bundle) : Rate (fun n => (d.p n).cost A) (d.h A) :=
  Classical.choose_spec (Rate.bounded (fun n => (d.p n).cost0 A) (d.bound A))

def cond (A B : Bundle) := d.h (A∪B) - d.h B
theorem conditional (A B : Bundle) : Rate (fun n => (d.p n).cond A B) (d.cond A B) :=
  (d.limit _).minus (d.limit _)

theorem h0 : d.h ∅ = 0 := (d.limit ∅).unique ((Rate.constant 0).congr (fun n => (d.p n).cost_empty.symm))
theorem mono {A B : Bundle} (sub : A ⊆ B) : d.h A ≤ d.h B :=
  (d.limit _).le (d.limit _) (fun n => (d.p n).cost_mono sub)
theorem sub (A B T : Bundle) : d.h (A ∪ B ∪ T) + d.h T ≤ d.h (A ∪ T) + d.h (B ∪ T) :=
  ((d.limit _).plus (d.limit _)).le ((d.limit _).plus (d.limit _)) (fun n => (d.p n).cost_sub A B T)

variable (i : ℕ) (M Z : Bundle)
def grow : RateModel where
  p n := (d.p n).extend i M Z
  bound A := by
    obtain ⟨b,hb⟩ := d.bound A
    obtain ⟨c,hc⟩ := d.bound Z
    refine ⟨b+c,fun n => ?_⟩
    rw [mul_add]
    exact ((d.p n).still_bounded i M Z A).trans (add_le_add (hb n) (hc n))

def loss (δ : ℝ) := Sample.extra δ + log 2 + exp 1
theorem slack (n : ℕ) (δ : ℝ) :
    ((d.p n).join Z).slack ((d.p n).side M) δ = loss δ + δ * (d.p n).cond Z M := by
  rw [Model.cond_eq]; rfl

theorem preserved {A : Bundle} (ha : i ∉ A) : (d.grow i M Z).h A = d.h A := by
  apply le_antisymm
  · exact ((d.grow i M Z).limit A).le (d.limit _) (fun n =>
      ((d.p n).old i M Z ha (by norm_num : (0:ℝ) < 1)).2)
  apply (d.limit A).close ((d.grow i M Z).limit A) (d.conditional Z M)
    (fun n => (d.p n).cond0 Z M)
  intro δ dpos
  refine ⟨loss δ,fun n => ?_⟩
  rw [← d.slack M Z]
  exact sub_le_iff_le_add.mp ((d.p n).old i M Z ha dpos).1

theorem created {A : Bundle} (ha : i ∉ A) (inc : A ⊆ M) :
    (d.grow i M Z).cond {i} A = d.cond Z A - d.cond Z M := by
  have t := (d.conditional Z A).minus (d.conditional Z M)
  have h := (d.grow i M Z).conditional {i} A
  have nn := fun n => (d.p n).cond0 Z M
  apply le_antisymm
  · apply h.close t (d.conditional Z M) nn
    intro δ pos
    refine ⟨loss δ,fun n => ?_⟩
    rw [← d.slack M Z]
    exact ((d.p n).created i M Z ha inc pos).2
  apply t.close h (d.conditional Z M) nn
  intro δ pos
  refine ⟨loss δ,fun n => ?_⟩
  rw [← d.slack M Z]
  exact sub_le_iff_le_add.mp ((d.p n).created i M Z ha inc pos).1

#print axioms preserved
#print axioms created
end RateModel
end
end Bag
