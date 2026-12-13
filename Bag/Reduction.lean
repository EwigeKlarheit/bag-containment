import Bag.Interpret
import Bag.StarSound
import Bag.StarReverseGap

namespace Bag
open Real Form
noncomputable section

abbrev K₀ : ℕ := 10^30
theorem castK : (K₀:ℝ) = 10^30 := by norm_num [K₀]

variable {σ : Type} [Fintype σ] (prog : σ → Ins σ) (s : σ)

theorem interpretation {d : Sample} (x : Letter (St σ) → d.Var) :
    (compile prog s).Good x ↔ Law prog s ((letters _).map x) := by
  have e := Expand.Agrees.formula prog s K₀ x
  rw [castK] at e
  exact e

theorem margin {d : Sample} (x : Letter (St σ) → d.Var) :
    evalList x (compile prog s).neg - evalList x (compile prog s).pos =
      ((letters _).map x).signal (s,0) -
        10^30 * (((letters _).map x).penalty (slow prog)).val := by
  have e := Expand.Agrees.main_score prog s K₀ x
  rw [castK,score] at e
  simpa only [neg_sub] using congrArg Neg.neg e

/-- The binary countermodel interpreted on precisely the variable table
    that was sent to the CQ compiler. -/
theorem binary_failure (h : Stops prog s) :
    ∃ (d : Sample) (x : Letter (St σ) → d.Var), Binary x ∧ ¬ (compile prog s).Good x := by
  obtain ⟨d,α,f,v,_,_,flat,bad⟩ := entropy_counter_uniform prog s h (10^30) (by norm_num)
  have b : Binary f := flat
  refine ⟨d,f ∘ v.read,b.relabel v.read,?_⟩
  rw [interpretation,unpack]
  exact bad

/-- A single weak, homogeneous, unconditional information inequality. -/
theorem iip : (compile prog s).Entropic ↔ ¬ Stops prog s := by
  constructor
  · intro law halt
    obtain ⟨d,x,_,bad⟩ := binary_failure prog s halt
    exact bad (law d x)
  intro h d x
  exact (interpretation prog s x).mpr (entropy_sound prog s h d _)

/-- The same two star queries work for arbitrary multiplicities and for sets. -/
theorem star_set : (compile prog s).SetInput ↔ ¬ Stops prog s := by
  constructor
  · intro law halt
    obtain ⟨d,x,b,bad⟩ := binary_failure prog s halt
    exact (compile prog s).counter x b.uniform bad law
  exact fun h D _ d _ => (compile prog s).sound ((iip prog s).mpr h) D d

theorem star_bag : (compile prog s).Bag ↔ ¬ Stops prog s :=
  ⟨fun law => (star_set prog s).mp (fun D _ d _ => law D d),
    fun h => (compile prog s).sound ((iip prog s).mpr h)⟩

#print axioms iip
#print axioms star_set
#print axioms star_bag
end
end Bag
