import Bag.Orbit
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic

namespace Bag.Rank
open Equiv Start

theorem double_code (u v : ℕ) : code (u+1) v = 2*code u v := by
  simp only [code,pow_succ]; ring

theorem unique_code {u v w t : ℕ} (h : code u v = code w t) : u = w ∧ v = t := by
  have zz : u ≠ 0 ↔ w ≠ 0 := by rw [← two_residue u v,← two_residue w t,h]
  induction u generalizing w with
  | zero =>
    have z : w = 0 := by omega
    subst w
    simp [code] at h
    exact ⟨rfl,h⟩
  | succ u ih =>
    cases w with
    | zero => omega
    | succ w =>
      rw [double_code,double_code] at h
      have eq := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
      have z : u ≠ 0 ↔ w ≠ 0 := by rw [← two_residue u v,← two_residue w t,eq]
      obtain ⟨a,b⟩ := ih eq z
      omega

theorem code_add (u v w t : ℕ) : code (u+w) (v+t) = code u v * code w t := by
  simp only [code,pow_add]; ring

variable {m h : ℕ}
abbrev Coord (m h : ℕ) := ZMod m × ZMod h

theorem origin_left (a : Action) : code a.u₀ a.v₀ ∣ 6 := by cases a <;> decide
theorem origin_right (a : Action) : code a.u₁ a.v₁ ∣ 6 := by cases a <;> decide
theorem shifted_origin (a : Action) : Shifted a a.u₀ a.v₀ a.u₁ a.v₁ :=
  ⟨0,0,rfl,rfl,rfl,rfl⟩

noncomputable section

def rate (cop : Nat.Coprime 6 m) (a : Action) : (ZMod m)ˣ :=
  ZMod.unitOfCoprime _ (cop.of_dvd_left (origin_right a)) /
  ZMod.unitOfCoprime _ (cop.of_dvd_left (origin_left a))

theorem rate_base (cop : Nat.Coprime 6 m) (a : Action) :
    (rate cop a : ZMod m) * (code a.u₀ a.v₀ : ZMod m) = (code a.u₁ a.v₁ : ZMod m) := by
  have eq := div_mul_cancel (ZMod.unitOfCoprime _ (cop.of_dvd_left (origin_right a)))
    (ZMod.unitOfCoprime _ (cop.of_dvd_left (origin_left a)))
  change rate cop a * _ = _ at eq
  simpa only [Units.val_mul,ZMod.coe_unitOfCoprime] using congrArg Units.val eq

theorem rate_step (cop : Nat.Coprime 6 m) {a : Action} {u v w t : ℕ} (mv : Shifted a u v w t) :
    (rate cop a : ZMod m) * (code u v : ZMod m) = (code w t : ZMod m) := by
  obtain ⟨x,y,rfl,rfl,rfl,rfl⟩ := mv
  rw [code_add,code_add,Nat.cast_mul,Nat.cast_mul,← mul_assoc,rate_base]

def bit (z : Bool) : ℕ := if z then 1 else 0

def memory (odd : Nat.Coprime 2 h) (z : Bool) : Perm (ZMod h) :=
  Equiv.addRight ((bit z:ℕ) : ZMod h) * Units.mulLeft (ZMod.unitOfCoprime 2 odd)

def tau (m h : ℕ) (k : ℕ) : Perm (Coord m h) :=
  Equiv.prodCongr (Equiv.addRight (k:ZMod m)) (1:Perm (ZMod h))

def gen (cop : Nat.Coprime 6 m) (odd : Nat.Coprime 2 h) (a : Action) (z : Bool) :
    Perm (Coord m h) :=
  Equiv.prodCongr (Units.mulLeft (rate cop a)) (memory odd z)

theorem tau_apply (x : Coord m h) (k : ℕ) :
    tau m h k x = (x.1+(k:ZMod m),x.2) := rfl

theorem gen_apply (cop : Nat.Coprime 6 m) (odd : Nat.Coprime 2 h)
    (a : Action) (z : Bool) (x : Coord m h) :
    gen cop odd a z x = ((rate cop a : ZMod m)*x.1,2*x.2+(bit z:ZMod h)) := by
  change ( _, (↑(ZMod.unitOfCoprime 2 odd):ZMod h)*x.2+(bit z:ZMod h)) = _
  rw [ZMod.coe_unitOfCoprime,Nat.cast_ofNat]; rfl

theorem tau_add (m h x y : ℕ) : tau m h (x+y) = tau m h x * tau m h y := by
  ext a <;> simp only [Perm.mul_apply,tau_apply,Nat.cast_add]
  ring

theorem gen_box (cop : Nat.Coprime 6 m) (odd : Nat.Coprime 2 h) (a : Action) (z : Bool) :
    gen cop odd a z * tau m h (code a.u₀ a.v₀) =
      tau m h (code a.u₁ a.v₁) * gen cop odd a z := by
  ext x <;> simp only [Perm.mul_apply,gen_apply,tau_apply,mul_add,rate_base]

theorem append [NeZero h] (odd : Nat.Coprime 2 h) (z : Bool) (w : ZMod h) {t : ℕ}
    (lt : w.val < 2^t) (size : 2^(t+1) ≤ h) :
    (memory odd z w).val = 2*w.val + bit z ∧ 2*w.val + bit z < 2^(t+1) := by
  have ib : bit z ≤ 1 := by cases z <;> decide
  rw [pow_succ] at size ⊢
  have e : memory odd z w = ((2*w.val+bit z:ℕ):ZMod h) := by
    change (↑(ZMod.unitOfCoprime 2 odd):ZMod h)*w+(bit z:ZMod h) = _
    rw [ZMod.coe_unitOfCoprime,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
  exact ⟨by rw [e,ZMod.val_natCast_of_lt (by omega)],by omega⟩

end
end Bag.Rank
