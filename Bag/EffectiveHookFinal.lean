import Bag.EffectiveHookPrim

/- Set-contained, connected simple directed graphs; no computable
   maximum edge-weight bound on witnessing finite databases. -/
namespace Bag.Effective.Flat
open Raw Corridor Reg Reg.Control Form
noncomputable section

def mold (d : Index) := gear (markSchema d) (markTable d) (mark_cover d)

def Promised (w : Pair) := Included true w ∧
  ∃ q p : CQ binary, Real q p w ∧ Sel.Simple q ∧ Sel.Simple p

def Costly (n : ℕ) (w : Pair) := ¬ Included false w ∧
  ∀ v : Trial, count false w.1 w.2.2 v < count false w.1 w.2.1 v →
    ∃ i j, i < v.1 ∧ j < v.1 ∧ n < read false v.2.2 (0,[i,j])

theorem iron_real (z : Syntax) : Real (Sel.wired (mold z.1) (heavyL z))
    (Sel.wired (mold z.1) (heavyR z)) (iron z) := by
  obtain ⟨x,y,h⟩ := markPair_eq z
  obtain ⟨u,v,e⟩ := selPair_eq (markSchema z.1) _ _ x y
  obtain ⟨i,hi⟩ := wpanel_eq _ _ (mark_cover z.1) _ u
  obtain ⟨j,hj⟩ := wpanel_eq _ _ (mark_cover z.1) _ v
  exact ⟨i,j,by simp only [iron,h,e,hi,hj]; rfl⟩

theorem iron_promised (b : Block) (n : ℕ) : Promised (iron (query b n)) := by
  let z := query b n
  have h := iron_real z
  have ok := proper_query b n
  have pos : 0 < (mold z.1).h := Nat.zero_lt_succ _
  exact ⟨h.set.mpr (Sel.wired_set _ _ _), _,_,h,
    Sel.wired_simple _ _ pos ok.1 (Sel.points_Q _ _),
    Sel.wired_simple _ _ pos ok.2.1 (Sel.points_P _ _)⟩

theorem iron_iff (b : Block) (n : ℕ) :
    Included false (iron (query b n)) ↔ ¬ Stops (Reg.Control.code b n) (beginAt b n) := by
  rw [(iron_real _).bag]
  constructor
  · intro law halt
    obtain ⟨D,fin,d,hd,gap⟩ := amplified b n halt
    obtain ⟨t,u,ne⟩ := two_tags _ _ gap
    obtain ⟨m,_,h⟩ := (Marked.star_set_fail_iff (inequality b n) D).mpr ⟨d,hd,gap⟩
    have bad : (markRight (query b n)).eval m < (markLeft (query b n)).eval m := by
      rw [mark_right,mark_left]; exact h
    exact Sel.wired_gap _ _ _ m t u ne (mark_standard b n).1.1 (mark_standard b n).2.1 bad law
  · exact fun h => Sel.wired_sound _ _ _ (marked_sound _ _ h)

theorem iron_nonRE (p : Pair → Prop)
    (ok : ∀ w, Promised w → (p w ↔ Included false w)) : ¬ REPred p := by
  obtain ⟨a,ha⟩ := universal_not_re
  obtain ⟨c,hc⟩ := compile_loop a
  intro hp
  have pre : REPred (fun i : ℕ => p (iron (query c (2^i)))) :=
    Partrec.comp hp (pr_iron.comp ((pr_query c).comp pr_two)).to_comp
  apply ha
  refine pre.of_eq fun i => ?_
  exact (ok _ (iron_promised c _)).trans ((iron_iff c _).trans
    (not_congr (exact_simulation a c hc i)))

theorem iron_undecidable (p : Pair → Prop)
    (ok : ∀ w, Promised w → (p w ↔ Included false w)) : ¬ ComputablePred p :=
  fun h => iron_nonRE p ok h.to_re

theorem raw_cost {q p : CQ binary} {w : Pair} (hw : Real q p w) (n : ℕ)
    (fail : ¬ Included false w)
    (bound : ∀ (D : Type) [Fintype D] (d : Input binary D), p.eval d < q.eval d →
      ∃ i j, n < Sel.edge d i j) : Costly n w := by
  refine ⟨fail,?_⟩
  obtain ⟨x,y,rfl⟩ := hw
  rintro ⟨k,z,u⟩ e
  change count false 0 (code bin p y) (k,z,u) < count false 0 (code bin q x) (k,z,u) at e
  by_cases h : z = []
  · subst z
    rw [count_code bin _ p y (Equiv.refl (Fin k)),count_code bin _ q x (Equiv.refl (Fin k))] at e
    obtain ⟨i,j,gt⟩ := bound (Fin k) _ e
    exact ⟨i.val,j.val,i.isLt,j.isLt,gt⟩
  · rw [empty_count bin false p y (k,z,u) h,empty_count bin false q x (k,z,u) h] at e
    exact (lt_irrefl _ e).elim

theorem iron_cost (b : Block) (n t : ℕ) (halt : Stops (Reg.Control.code b n) (beginAt b n))
    (h : Long b n t) : Costly (floorSize t) (iron (query b n)) := by
  refine raw_cost (iron_real _) _ (fun e => (iron_iff b n).mp e halt) ?_
  intro D _ d bad
  obtain ⟨s,x,y,h1,h2⟩ := Sel.raw_witness _ _ _ d bad
  exact ⟨x,y,(marked_mass b n t h s h1).trans h2⟩

theorem no_binary_multiplicity_bound (f : Pair → ℕ) (hf : Computable f) :
    ∃ w, Promised w ∧ Costly (f w) w := by
  obtain ⟨b,hb⟩ := unbounded_clock
  obtain ⟨n,t,hs,ht,gt⟩ := hb _
    (hf.comp (pr_iron.comp ((pr_query b).comp pr_two)).to_comp)
  obtain ⟨no,h⟩ := iron_cost b _ _ hs ht
  refine ⟨_,iron_promised b _,no,?_⟩
  intro v e
  obtain ⟨i,j,u,w,k⟩ := h v e
  exact ⟨i,j,u,w,(gt.trans_le (below_floor t)).trans k⟩

#print axioms iron_real
#print axioms iron_promised
#print axioms iron_iff
#print axioms iron_nonRE
#print axioms iron_undecidable
#print axioms iron_cost
#print axioms no_binary_multiplicity_bound
end
end Bag.Effective.Flat
