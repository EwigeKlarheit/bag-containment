import Bag.EffectiveFormat
import Bag.EffectiveUndecidable

/- A single ordinary list syntax, not a code that invokes the machine
   translation as part of evaluation. Fixed head and constant lists are
   empty on all hard pairs. -/
namespace Bag.Effective.Flat
noncomputable section

def TypedPair (w : Pair) : Prop :=
  ∃ (R : Type) (a : R → Type) (s : Schema a) (q p : Raw.CQ a)
    (x : Names q.V) (y : Names p.V),
    q.Standard ∧ p.Standard ∧ w = (0,code s q x,code s p y)

theorem typed (z : Syntax) (v : valid z) : TypedPair (flatten z) := by
  obtain ⟨x,y,h⟩ := flatten_eq z
  exact ⟨_,_,_,_,_,x,y,v.1,v.2,h⟩

theorem strict_bag_RE : REPred (fun z => ¬bagBag z) := by
  have pre : REPred (fun z => ¬Included false (flatten z)) :=
    Partrec.comp (counter_RE false) pr_flatten.to_comp
  exact pre.of_eq fun z => not_congr (flatten_bag z)

theorem strict_set_RE : REPred (fun z => ¬bagSet z) := by
  have pre : REPred (fun z => ¬Included true (flatten z)) :=
    Partrec.comp (counter_RE true) pr_flatten.to_comp
  exact pre.of_eq fun z => not_congr (flatten_set z)

theorem hardness (p : ℕ → Prop) (hp : REPred p) :
    ∃ f : ℕ → Pair, Primrec f ∧ ∀ n, TypedPair (f n) ∧
      (Included false (f n) ↔ ¬ p n) ∧ (Included true (f n) ↔ ¬ p n) := by
  obtain ⟨g,hg,h⟩ := joint_hardness p hp
  refine ⟨flatten ∘ g,pr_flatten.comp hg,fun n => ?_⟩
  obtain ⟨v,a,b⟩ := h n
  exact ⟨typed _ v,(flatten_bag _).trans a,(flatten_set _).trans b⟩

theorem no_semidecider (p : Pair → Prop)
    (ok : ∀ w, TypedPair w → (Included false w ↔ Included true w) →
      (p w ↔ Included false w)) : ¬ REPred p := by
  intro h
  apply Effective.no_semidecider (p ∘ flatten) _ (Partrec.comp h pr_flatten.to_comp)
  intro z v e
  exact (ok _ (typed z v)
    ((flatten_bag _).trans (e.trans (flatten_set _).symm))).trans (flatten_bag z)

theorem nonRE (s : Bool) : ¬ REPred (Included s) := by
  cases s
  · exact no_semidecider _ (fun _ _ _ => Iff.rfl)
  · exact no_semidecider _ (fun _ _ h => h.symm)

theorem undecidable (s : Bool) : ¬ ComputablePred (Included s) :=
  fun h => nonRE s h.to_re

theorem complete (s : Bool) :
    REPred (fun w => ¬ Included s w) ∧
    (∀ p : ℕ → Prop, REPred p →
      ∃ f : ℕ → Pair, Primrec f ∧ ∀ n, TypedPair (f n) ∧
       (¬ Included s (f n) ↔ p n)) := by
  refine ⟨counter_RE s,fun p hp => ?_⟩
  obtain ⟨f,hf,h⟩ := hardness p hp
  refine ⟨f,hf,fun n => ⟨(h n).1,?_⟩⟩
  cases s
  · exact (not_congr (h n).2.1).trans not_not
  · exact (not_congr (h n).2.2).trans not_not

#print axioms strict_bag_RE
#print axioms strict_set_RE
#print axioms hardness
#print axioms no_semidecider
#print axioms nonRE
#print axioms undecidable
#print axioms complete
end
end Bag.Effective.Flat
