import Bag.EffectiveMass
import Bag.EffectiveSelectorSyntax
import Bag.EffectiveSelectorGap

/- Effective nonexistence of a multiplicity bound, even on inputs that
   are always contained on sets.  The schema is allowed to vary. -/
namespace Bag.Effective
open Raw Reg Reg.Control Form
noncomputable section

def heavyL (z : Syntax) := Sel.Q (markLeft z) (markRight z)
def heavyR (z : Syntax) := Sel.P' (markLeft z) (markRight z)
def heavyBag (z : Syntax) := (heavyL z).Bag (heavyR z)
def heavySet (z : Syntax) := (heavyL z).SetInput (heavyR z)
def proper (z : Syntax) := (heavyL z).Safe ∧ (heavyR z).Safe ∧
  (heavyL z).Positive ∧ (heavyR z).Positive

theorem promise (z : Syntax) : heavySet z := Sel.promise _ _

variable (b : Block) (n : ℕ)
theorem proper_query : proper (query b n) :=
  Sel.syntactic (mark_standard b n).1.1 (mark_standard b n).2.1

theorem marked_sound (h : ¬Stops (code b n) (beginAt b n)) :
    (markLeft (query b n)).Bag (markRight (query b n)) := by
  rw [mark_left,mark_right]
  apply (Marked.bag_iff _).mpr
  exact Form.mark_sound _ (fun s x => (good b x).mpr ((iip _ _).mpr h s _))

theorem heavy_iff : heavyBag (query b n) ↔ ¬Stops (code b n) (beginAt b n) := by
  constructor
  · intro law halt
    obtain ⟨D,fin,d,hd,gap⟩ := amplified b n halt
    obtain ⟨t,u,ne⟩ := two_tags _ _ gap
    obtain ⟨m,_,h⟩ := (Marked.star_set_fail_iff (inequality b n) D).mpr ⟨d,hd,gap⟩
    have bad : (markRight (query b n)).eval m < (markLeft (query b n)).eval m := by
      rw [mark_right,mark_left]; exact h
    exact not_lt_of_ge (law D _) (Sel.realize _ _ m t u ne
      (mark_standard b n).1.1 (mark_standard b n).2.1 bad)
  · intro h D _ d
    by_contra! bad
    obtain ⟨m,_,lt,_⟩ := Sel.extract _ _ d bad
    exact not_lt_of_ge (marked_sound b n h D m) lt

/-- All terms are checked on a set-promised subclass; the computability
    requirement on a hypothetical recognizer is only correctness there. -/
theorem heavy_nonRE (p : Syntax → Prop)
    (ok : ∀ z, proper z → heavySet z → (p z ↔ heavyBag z)) : ¬ REPred p := by
  obtain ⟨a,ha⟩ := universal_not_re
  obtain ⟨c,hc⟩ := compile_loop a
  intro hp
  have pre : REPred (fun i : ℕ => p (query c (2^i))) :=
    Partrec.comp hp ((pr_query c).comp pr_two).to_comp
  apply ha
  refine pre.of_eq fun i => ?_
  exact (ok _ (proper_query c _) (promise _)).trans
    ((heavy_iff c _).trans (not_congr (exact_simulation a c hc i)))

theorem heavy_undecidable : ¬ ComputablePred heavyBag :=
  fun h => heavy_nonRE _ (fun _ _ _ => Iff.rfl) h.to_re

theorem heavy_lower (t : ℕ) (h : Long b n t) {D : Type} [Fintype D]
    (d : Input (Sel.ar (Marked.ar (I:=Col (dims b n)))) D)
    (bad : (heavyR (query b n)).eval d < (heavyL (query b n)).eval d) :
    ∃ i, floorSize t < d (.inl true) (fun _ => i) := by
  obtain ⟨m,i,h1,h2⟩ := Sel.extract _ _ d bad
  exact ⟨i,(marked_mass b n t h m h1).trans h2⟩

/-- For any total computable bound on maximum fact weight, one can find
    a set-contained pair which fails under bag semantics but every finite
    witnessing bag exceeds the proposed bound on an actual unary fact. -/
theorem no_multiplicity_bound (f : Syntax → ℕ) (hf : Computable f) :
    ∃ z, proper z ∧ heavySet z ∧ ¬heavyBag z ∧
      ∀ (D : Type) [Fintype D] (d : Input (Sel.ar (Marked.ar (I:=Col z.1))) D),
       (heavyR z).eval d < (heavyL z).eval d → ∃ i, f z < d (.inl true) (fun _ => i) := by
  obtain ⟨c,hc⟩ := unbounded_clock
  obtain ⟨i,t,hs,ht,gt⟩ := hc _ (hf.comp ((pr_query c).comp pr_two).to_comp)
  refine ⟨query c (2^i),proper_query _ _,promise _,fun e => (heavy_iff _ _).mp e hs,?_⟩
  intro D _ d bad
  obtain ⟨j,hj⟩ := heavy_lower c _ t ht d bad
  exact ⟨j,(gt.trans_le (below_floor t)).trans hj⟩

#print axioms promise
#print axioms proper_query
#print axioms heavy_iff
#print axioms heavy_nonRE
#print axioms heavy_undecidable
#print axioms heavy_lower
#print axioms no_multiplicity_bound
end
end Bag.Effective
