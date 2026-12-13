import Bag.Labels
namespace Bag
open Charge

variable {α : Type*} [SemilatticeSup α] [OrderBot α] [Info α]
variable {e : ℝ} {p : ℕ}

/-- (66), with an ordered direction on each edge. -/
def moveCost (G : Arr α) (Y Z : Ix → α) :=
  pairs fun i j => cond (Y j) (Z i ⊔ G i j)

theorem move_iff (G : Arr α) (Y Z : Ix → α) :
    (moveCost G Y Z).Spec e ↔ Carry G Y Z e :=
  ⟨fun h {_ _} a => h _ _ a,fun h _ _ a => h a⟩

theorem move_cap (G : Arr α) (Y Z : Ix → α) (he : 0 ≤ e) (ok : Carry G Y Z e) :
    (moveCost G Y Z).val ≤ 64*e := cap2 _ e he (fun _ _ a => ok a)

def succR (j : Fin p) : Fin p := ⟨(j.val+1)%p,Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩

namespace Labels
variable (r : Labels α)

def localCost (V : Ix → α) := Charge.all fun i => cond (V i) (r.x i)

def readCost (D : Fin p → Ix → α) (pos : 0 < p) :=
  (Charge.all fun j => r.localCost (D j)) ⊞ (Charge.all fun i => cond (r.Z i) (D ⟨0,pos⟩ i))

def cross (a : Action) (z : Bool) : Charge :=
  r.quality (r.G a z) ⊞
    (quads fun i h l j => cond (r.last a i j)
      (r.G a z i h ⊔ (r.first a h l ⊔ r.G a z j l)))

def stable : Charge :=
  r.localCost r.Z ⊞ r.readCost r.D₂ (by decide) ⊞ r.readCost r.D₃ (by decide) ⊞
    (Charge.all fun a => Charge.all fun z => r.cross a z)

def turn (D : Fin p → Ix → α) := Charge.all fun j => moveCost r.T (D j) (D (succR j))
def border : Charge :=
  r.turn r.D₂ ⊞ r.turn r.D₃ ⊞
    (Charge.all fun a => Charge.all fun z => moveCost (r.G a z) r.Z r.Z)

def chip := r.origin ⊞ r.stable ⊞ r.border

theorem turn_cap (D : Fin p → Ix → α) (he : 0 ≤ e) (ok : (r.turn D).Spec e) :
    (r.turn D).val ≤ (p:ℝ)*(64*e) := by
  have t : ∀ j, (moveCost r.T (D j) (D (succR j))).val ≤ 64*e :=
    fun j => move_cap _ _ _ he ((move_iff ..).mp (ok j))
  simpa using cap (fun j => moveCost r.T (D j) (D (succR j))) _ t

theorem border_cap (he : 0 ≤ e) (ok : r.border.Spec e) :
    r.border.val ≤ 960*e := by
  let f := fun a z => moveCost (r.G a z) r.Z r.Z
  have step (a : Action) : (Charge.all (f a)).val ≤ (Fintype.card Bool:ℝ)*(64*e) :=
    cap _ _ (fun z => move_cap _ _ _ he ((move_iff ..).mp (ok.2.2 a z)))
  have main := cap (fun a => Charge.all (f a)) _ step
  have acts : Fintype.card Action = 5 := by decide
  norm_num [acts] at main
  change (r.turn r.D₂).val + ((r.turn r.D₃).val +
      (Charge.all (fun a => Charge.all (f a))).val) ≤ 960*e
  have two := r.turn_cap r.D₂ he ok.1
  have three := r.turn_cap r.D₃ he ok.2.1
  norm_num at two three
  linarith only [main,two,three]

variable {r : Labels α}
/-- The hypotheses below follow from a single bound on the finite sum. -/
structure Ready (r : Labels α) (e : ℝ) : Prop where
  initial : r.origin.val ≤ e
  stable : r.stable.Spec (4*e)
  border : r.border.Spec (4*e)

theorem ready (he : r.chip.val ≤ e) : Ready r e := by
  have t := r.chip.sound (show r.chip.val ≤ 4*e by linarith only [he,r.chip.nonneg])
  exact ⟨(le_add_of_nonneg_right (r.stable ⊞ r.border).nonneg).trans he,t.2.1,t.2.2⟩

namespace Ready
variable (o : Ready r e)
def data := r.start o.initial

include o in
theorem z : LocalVar r.frame (4*e) r.Z := fun i => o.stable.1 i

def d₂ : Residue o.data r.Z 2 :=
  ⟨by decide,r.D₂,o.stable.2.1.1,o.stable.2.1.2,fun j => (move_iff ..).mp (o.border.1 j)⟩
def d₃ : Residue o.data r.Z 3 :=
  ⟨by decide,r.D₃,o.stable.2.2.1.1,o.stable.2.2.1.2,fun j => (move_iff ..).mp (o.border.2.1 j)⟩

def gen (a : Action) (z : Bool) : Generator o.data r.Z a where
  G := r.G a z
  good := (r.quality_iff _).mp (o.stable.2.2.2 a z).1
  fixed := (move_iff ..).mp (o.border.2.2 a z)
  box := by
    rw [data,r.at_first,r.at_last]
    exact fun {i h l j} b c d f g k => (o.stable.2.2.2 a z).2 i h l j b c d f g k

end Ready
end Labels
end Bag
