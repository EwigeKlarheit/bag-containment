import Bag.RegPrim
import Bag.RegSearch
import Mathlib.Computability.Halting

/- A single command semidecides the universal halting set by progressively
   increasing the fuel of Mathlib's evaluator. Only the input register varies. -/
namespace Bag.Reg
open Encodable Denumerable
open Nat.Partrec (Code)
open Nat.Partrec.Code

namespace Compiler

noncomputable def check (n k : ℕ) : ℕ :=
  cond (evaln k (ofNat Code n) 0).isSome 0 1

theorem check_prim : Primrec₂ check := by
  exact .mk (Primrec.cond (Primrec.option_isSome.comp
    (primrec_evaln.comp ((Primrec.snd.pair ((Primrec.ofNat Code).comp Primrec.fst)).pair
      (Primrec.const 0)))) (Primrec.const 0) (Primrec.const 1))

theorem check_iff (n : ℕ) : (∃ k, check n k = 0) ↔ (eval (ofNat Code n) 0).Dom := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨k, h⟩
    unfold check at h
    cases he : evaln k (ofNat Code n) 0 with
    | none => simp [he] at h
    | some m => exact ⟨m, evaln_sound (Option.mem_def.mpr he)⟩
  · rintro ⟨m, hm⟩
    obtain ⟨k, hk⟩ := evaln_complete.mp hm
    exact ⟨k, by simp [check, Option.mem_def.mp hk]⟩

end Compiler
open Compiler

theorem universal_spec : ∃ a : Cmd, ∀ n, Terminates a n ↔ (eval (ofNat Code n) 0).Dom := by
  obtain ⟨a, h⟩ := binary check_prim
  exact ⟨_, fun n => (search (test_of_binary h) n).trans (check_iff n)⟩

theorem universal_complete :
    ∃ a : Cmd, REPred (Terminates a) ∧ ¬ REPred (fun n => ¬ Terminates a n) := by
  obtain ⟨a, ha⟩ := universal_spec
  have r := (eval_part.comp (Computable.ofNat Code) (Computable.const 0)).dom_re
  refine ⟨a, r.of_eq (fun n => (ha n).symm), fun h => ComputablePred.halting_problem_not_re 0 ?_⟩
  have pre : REPred (fun c : Code => ¬ Terminates a (encode c)) :=
    Partrec.comp h Computable.encode
  exact pre.of_eq fun c => not_congr (by simpa using ha (encode c))

theorem universal_not_re : ∃ a : Cmd, ¬ REPred (fun n => ¬ Terminates a n) := by
  obtain ⟨a, _, h⟩ := universal_complete
  exact ⟨a, h⟩

theorem universal : ∃ a : Cmd, ¬ ComputablePred (Terminates a) := by
  obtain ⟨a, h⟩ := universal_not_re
  exact ⟨a, fun hp => h hp.not.to_re⟩

#print axioms universal_spec
#print axioms universal_complete
#print axioms universal_not_re
#print axioms universal
end Bag.Reg
