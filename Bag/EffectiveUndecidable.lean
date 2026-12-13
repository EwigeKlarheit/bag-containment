import Bag.EffectiveNatural
import Bag.EffectiveSyntax
import Bag.RegReductions

/- The source of undecidability is Mathlib's enumerable universal halting
   problem. We quantify over a fixed finite control and an arbitrary input
   n; every list operation that depends on n has a Primrec proof. -/
namespace Bag.Effective
open Reg Reg.Control
noncomputable section

def query (b : Block) (n : ℕ) : Syntax :=
  emit (dims b n) (trim (encodeTerms b n))

theorem pr_query (b : Block) : Primrec (query b) :=
  pr_emit.comp ((Primrec.const (width b)).pair Primrec.id) (pr_trim.comp (pr_encodeTerms b))

theorem query_bag (b : Block) (n : ℕ) :
    bagBag (query b n) ↔ ¬ Stops (code b n) (beginAt b n) := by
  rw [query,bagBag_emit]
  exact ⟨fun h => complete b n (fun D _ d _ => h D d),sound b n⟩

theorem query_set (b : Block) (n : ℕ) :
    bagSet (query b n) ↔ ¬ Stops (code b n) (beginAt b n) := by
  rw [query,bagSet_emit]
  exact ⟨complete b n,fun h D _ d _ => sound b n h D d⟩

theorem reduction (a : Cmd) :
    ∃ f : ℕ → Syntax, Primrec f ∧ ∀ n, valid (f n) ∧
      (bagBag (f n) ↔ ¬ Terminates a n) ∧ (bagSet (f n) ↔ ¬ Terminates a n) := by
  obtain ⟨b,hb⟩ := compile_loop a
  refine ⟨fun n => query b (2^n),(pr_query b).comp pr_two,fun n => ⟨valid_emit _ _,?_,?_⟩⟩
  · exact (query_bag b _).trans (not_congr (exact_simulation a b hb n))
  · exact (query_set b _).trans (not_congr (exact_simulation a b hb n))

/-- A single primitive recursive transformation reduces any enumerable
    predicate to *non*-containment under both input conventions. -/
theorem joint_hardness (p : ℕ → Prop) (hp : REPred p) :
    ∃ f : ℕ → Syntax, Primrec f ∧ ∀ n, valid (f n) ∧
      (bagBag (f n) ↔ ¬ p n) ∧ (bagSet (f n) ↔ ¬ p n) := by
  obtain ⟨a,ha⟩ := universal_reductions
  obtain ⟨g,hg,h⟩ := ha p hp
  obtain ⟨f,hf,e⟩ := reduction a
  refine ⟨f ∘ g,hf.comp hg,fun n => ?_⟩
  obtain ⟨v,x,y⟩ := e (g n)
  exact ⟨v,x.trans (not_congr (h n)),y.trans (not_congr (h n))⟩

/-- No semidecision procedure can be correct even just on well-formed
    pairs on which the two semantics happen to agree. -/
theorem no_semidecider (p : Syntax → Prop)
    (ok : ∀ z, valid z → (bagBag z ↔ bagSet z) → (p z ↔ bagBag z)) :
    ¬ REPred p := by
  obtain ⟨a,ha⟩ := universal_not_re
  obtain ⟨f,hf,h⟩ := reduction a
  intro semidec
  have pre : REPred (fun n => p (f n)) := Partrec.comp semidec hf.to_comp
  apply ha
  refine pre.of_eq fun n => ?_
  obtain ⟨v,x,y⟩ := h n
  exact (ok _ v (x.trans y.symm)).trans x

theorem bag_nonRE : ¬ REPred bagBag := no_semidecider _ (fun _ _ _ => Iff.rfl)
theorem set_nonRE : ¬ REPred bagSet := no_semidecider _ (fun _ _ h => h.symm)

theorem bag_undecidable : ¬ ComputablePred bagBag := fun h => bag_nonRE h.to_re
theorem set_undecidable : ¬ ComputablePred bagSet := fun h => set_nonRE h.to_re

#print axioms pr_query
#print axioms query_bag
#print axioms query_set
#print axioms reduction
#print axioms joint_hardness
#print axioms no_semidecider
#print axioms bag_nonRE
#print axioms set_nonRE
#print axioms bag_undecidable
#print axioms set_undecidable
end
end Bag.Effective

