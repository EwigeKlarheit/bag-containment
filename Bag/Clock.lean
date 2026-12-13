import Bag.Delivery

namespace Bag.Rank
open Equiv Finset Start
variable {Ω : Type*} {B : ℝ} [DecidableEq Ω]

def Damage (g : Perm Ω) (U V : Finset Ω) (B : ℝ) :=
  ∃ W, W ⊆ U ∧ (∀ u ∈ W, g u ∈ V) ∧ (U.card:ℝ) - (W.card:ℝ) ≤ B

structure Clock (Ω : Type*) where
  shift : ℕ → Perm Ω
  G : Action → Bool → Perm Ω
  Z : Finset Ω
  D : (p : ℕ) → Fin p → Finset Ω

namespace Clock
variable (c : Clock Ω)
structure Ok (c : Clock Ω) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  times : ∀ m n, c.shift (m+n) = c.shift m * c.shift n
  box : ∀ a z, c.G a z * c.shift (code a.u₀ a.v₀) = c.shift (code a.u₁ a.v₁) * c.G a z
  div : ∀ p : ℕ, ∀ (lo : 2 ≤ p), p ≤ 3 → c.Z ⊆ c.D p ⟨0,by omega⟩
  step : ∀ p : ℕ, 2 ≤ p → p ≤ 3 → ∀ j, Damage (c.shift 1) (c.D p j) (c.D p (succR j)) B
  fixed : ∀ a z, Damage (c.G a z) c.Z c.Z B

noncomputable section
variable (K : Type*) [DivisionRing K] [Fintype Ω]

def letters : Labels (Space K Ω) where
  x := rows K Ω
  unit := link K 1
  T := link K (c.shift 1)
  T₂ := link K (c.shift 2)
  T₃ := link K (c.shift 3)
  G a z := link K (c.G a z)
  Z := proj K c.Z
  D₂ j := proj K (c.D 2 j)
  D₃ j := proj K (c.D 3 j)

theorem unit : (c.letters K).E = link K (1:Perm Ω) := by
  funext i j
  change link K (1:Perm Ω) (min i j) (max i j) = _
  rcases le_total i j with h|h
  · rw [min_eq_left h,max_eq_right h]
  rw [min_eq_right h,max_eq_left h,rev K 1 j i,inv_one]

theorem nice (g : Perm Ω) : Good (c.letters K).frame 0 (link K g) :=
  links_good rfl (c.unit K) g

theorem perfect (g : Perm Ω) : ((c.letters K).quality (link K g)).Spec 0 :=
  ((c.letters K).quality_iff _).mpr (c.nice K g)

variable (ok : c.Ok B)
include ok in
theorem origin : (c.letters K).origin.val = 0 := by
  have two : c.shift 2 = c.shift 1 * c.shift 1 := ok.times 1 1
  have three : c.shift 3 = c.shift 1 * (c.shift 1 * c.shift 1) := by
    rw [show 3 = 1+2 by rfl,ok.times,two]
  apply Charge.exact0
  refine ⟨(independent K Ω).le,?_,c.perfect K _,c.perfect K _,c.perfect K _,?_,?_⟩
  · rw [c.unit]; exact c.perfect K 1
  · intro i j k a b d
    change C (link K (c.shift 2) i k) (link K (c.shift 1) i j ⊔ link K (c.shift 1) j k) ≤ 0
    rw [two]
    exact latin_two K _ a b d
  · intro i h l j a b d m n o
    change C (link K (c.shift 3) i j) (link K (c.shift 1) i h ⊔
      (link K (c.shift 1) h l ⊔ link K (c.shift 1) l j)) ≤ 0
    rw [three]
    exact latin_cube K _ a b d m n o

theorem local_zero (U : Finset Ω) : ((c.letters K).localCost (proj K U)).Spec 0 :=
  fun i => c_le (proj_mono K (subset_univ _) i)

include ok in
theorem stable : (c.letters K).stable.val = 0 := by
  apply Charge.exact0
  refine ⟨c.local_zero K _,⟨fun j => c.local_zero K _,fun i =>
    c_le (proj_mono K (ok.div 2 (by decide) (by decide)) i)⟩,
    ⟨fun j => c.local_zero K _,fun i => c_le (proj_mono K (ok.div 3 (by decide) (by decide)) i)⟩,?_⟩
  intro a z
  have h1 : (c.letters K).first a = link K (c.shift (code a.u₀ a.v₀)) := by cases a <;> rfl
  have h2 : (c.letters K).last a = link K (c.shift (code a.u₁ a.v₁)) := by cases a <;> rfl
  refine ⟨c.perfect K _,?_⟩
  intro i h l j b d f m n p
  change C ((c.letters K).last a i j) (link K (c.G a z) i h ⊔
    ((c.letters K).first a h l ⊔ link K (c.G a z) j l)) ≤ 0
  rw [h1,h2]
  exact latin_square K (ok.box a z) b d f m n p

theorem limited {g : Perm Ω} {U V : Finset Ω} (h : Damage g U V B) :
    (moveCost (link K g) (proj K U) (proj K V)).Spec B := by
  obtain ⟨W,sub,send,le⟩ := h
  exact fun i j _ => (partial_delivery K sub send i j).trans le

include ok in
theorem cover : (c.letters K).chip.val ≤ 960 * B := by
  have bnd := (c.letters K).border_cap ok.nonneg
    ⟨fun j => limited K (ok.step 2 (by decide) (by decide) j),
     fun j => limited K (ok.step 3 (by decide) (by decide) j),
     fun a z => limited K (ok.fixed a z)⟩
  change (c.letters K).origin.val + ((c.letters K).stable.val + (c.letters K).border.val) ≤ _
  rwa [c.origin K ok,c.stable K ok,zero_add,zero_add]

end
end Clock
end Bag.Rank
