import Bag.EffectiveJBound

/- The width constant is outside the quantifier over algorithms, inputs
   and even recursively enumerable predicates.  The common reduction
   makes the same decision under both database conventions. -/
namespace Bag.Effective.Sharp
open Reg Reg.Control Form Flat
noncomputable section

variable (C : ℕ → Pair → Prop) (test : Bool → Pair → Prop) (size : ℕ → Pair → Prop)

def Within (K : ℕ) (w : Pair) := ∃ k, k ≤ K ∧ C k w

def Fixed (K : ℕ) :=
  ∀ (p : ℕ → Prop), REPred p →
    ∃ f : ℕ → Pair, Primrec f ∧
      ∀ n, Within C K (f n) ∧ ∀ s, test s (f n) ↔ ¬p n

def Series :=
  ∀ b : Block, ∃ (k : ℕ) (f : ℕ → Pair), Primrec f ∧ ∀ n,
    C k (f n) ∧ (∀ s, test s (f n) ↔ ¬Stops (Reg.Control.code b n) (beginAt b n)) ∧
    ∀ t, Stops (Reg.Control.code b n) (beginAt b n) → Long b n t → size (floorSize t) (f n)

def Accurate (K : ℕ) (s : Bool) (p : Pair → Prop) :=
  ∀ w, Within C K w → (test false w ↔ test true w) → (p w ↔ test s w)

structure Conclusion (K : ℕ) : Prop where
  enumerates : ∀ s, REPred (fun w => ¬test s w)
  complete : Fixed C test K
  nonRE : ∀ s p, Accurate C test K s p → ¬REPred p
  undecidable : ∀ s p, Accurate C test K s p → ¬ComputablePred p
  unbounded : ∀ (f : Pair → ℕ), Computable f →
    ∃ w n, Within C K w ∧ (∀ s, ¬test s w) ∧ f w < n ∧ size n w

theorem from_series (full : Series C test size) (r : ∀ s, REPred (fun w => ¬test s w)) :
    ∃ K, Conclusion C test size K := by
  obtain ⟨a,ha⟩ := universal_reductions
  obtain ⟨b,hb⟩ := compile_loop a
  obtain ⟨k,f,hf,h⟩ := full b
  obtain ⟨d,hd⟩ := unbounded_clock
  obtain ⟨l,g,hg,u⟩ := full d
  let K := max k l
  have c : Fixed C test K := by
    intro p hp
    obtain ⟨m,hm,e⟩ := ha p hp
    refine ⟨fun i => f (2 ^ m i),hf.comp (pr_two.comp hm),fun i => ?_⟩
    obtain ⟨v,w,_⟩ := h (2 ^ m i)
    exact ⟨⟨k,le_max_left _ _,v⟩,fun s => (w s).trans
      (not_congr ((exact_simulation a b hb (m i)).trans (e i)))⟩
  have nr : ∀ s p, Accurate C test K s p → ¬ REPred p := by
    intro s p hp re
    obtain ⟨r',hr,nr⟩ := universal_complete
    obtain ⟨m,hm,e⟩ := c _ hr
    have pull : REPred (fun i => p (m i)) := Partrec.comp re hm.to_comp
    exact nr (pull.of_eq fun i =>
      (hp _ (e i).1 (((e i).2 false).trans ((e i).2 true).symm)).trans ((e i).2 s))
  refine ⟨K,r,c,nr,fun s p h y => nr s p h y.to_re,?_⟩
  intro v hv
  obtain ⟨n,t,stop,run,e⟩ := hd _ (hv.comp (hg.comp pr_two).to_comp)
  obtain ⟨x,y,z⟩ := u (2 ^ n)
  exact ⟨_,_,⟨l,le_max_right _ _,x⟩,fun s h => (y s).mp h stop,
    e.trans_le (below_floor t),z t stop run⟩

#print axioms from_series
end
end Bag.Effective.Sharp
