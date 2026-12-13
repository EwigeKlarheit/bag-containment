import Bag.RegUniversal

/- Primitive recursive many-one reductions to the same fixed command. This
   stronger interface is useful when the target admits only a numeric input. -/
namespace Bag.Reg
open Encodable Denumerable
open Nat.Partrec (Code)
open Nat.Partrec.Code

theorem universal_reductions : ∃ a : Cmd, ∀ p : ℕ → Prop, REPred p →
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ n, Terminates a (g n) ↔ p n := by
  obtain ⟨a, ha⟩ := universal_spec
  refine ⟨a, fun p hp => ?_⟩
  unfold REPred at hp
  obtain ⟨c, hc⟩ := exists_code.mp (Partrec.nat_iff.mp (hp.map (Computable.const (0:ℕ)).to₂))
  refine ⟨fun n => encode (Code.comp c (Code.const n)),
    Primrec.encode.comp (primrec₂_comp.comp (Primrec.const c) primrec_const), fun n => ?_⟩
  rw [ha]
  simp [eval, hc, Part.assert]

#print axioms universal_reductions
end Bag.Reg
