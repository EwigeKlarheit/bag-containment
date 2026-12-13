import Bag.EffectiveTriplePrint
import Bag.EffectiveTripleModel
import Bag.EffectiveTripleLock
import Bag.EffectiveTripleTree
import Bag.EffectiveGraphHeight

/- The flat writer, exact realization, bounded width and rooted
   substitution refer to the very same output list of atom occurrences. -/
namespace Bag.Effective.Flat
open Raw Gadget
noncomputable section

def RealTernary (q p : CQ Triple.ternary) (w : Pair) : Prop :=
  ∃ (x : Names q.V) (y : Names p.V), w = (0,code ter q x,code ter p y)

def TernaryShape (k : ℕ) (q : CQ Triple.ternary) : Prop :=
  q.Safe ∧ q.Regular ∧ q.body.Nodup ∧ Triple.Connected q.body ∧ Width.Path q.body k

def TriplePair (k : ℕ) (w : Pair) : Prop :=
  ∃ q p : CQ Triple.ternary, RealTernary q p w ∧ TernaryShape k q ∧ TernaryShape k p ∧
    ∃ d ≤ k, Width.Acyclic p.body d

variable {R : Type} {a : R → Type} (m : Triple.Layout a) {k : ℕ}

def tripleWidth (k : ℕ) := max (k + (40*m.b+8)) (4*(20*m.b+10+1)+(20*m.b+10))

theorem ternary_side (q : CQ a)
    (s : q.Safe) (c : Triple.Connected q.body) (r : q.Regular) (p : Width.Path q.body k) :
    TernaryShape (tripleWidth m k) (expand (Triple.branch m) q) := by
  refine ⟨Triple.safe m q s,Triple.regular m q r,Triple.nodup m q r,
    Triple.connected m q c,?_⟩
  obtain ⟨B,hw,h⟩ := Triple.path m q k p
  exact ⟨B,fun i => (hw i).trans (Nat.succ_le_succ (le_max_left _ _)),h⟩

variable [Fintype R] (s : Schema a) (q p : CQ a) (x : Names q.V) (y : Names p.V) {w : Pair}

theorem triple_shape (e : w = (0,code s q x,code s p y)) (hq : q.Safe) (hp : p.Safe)
    (cq : Triple.Connected q.body) (cp : Triple.Connected p.body) (rq : q.Regular) (rp : p.Regular)
    (pq : Width.Path q.body k) (pp : Width.Path p.body k)
    (hj : Width.Join p.body m.x m.y m.z 4) :
    TriplePair (tripleWidth m k) (triple m s w) := by
  obtain ⟨u,v,eq⟩ := triple_correct m s q p x y e
  exact ⟨_,_,⟨u,v,eq⟩,ternary_side m q hq cq rq pq,ternary_side m p hp cp rp pp,
    _,le_max_right _ _,Triple.acyclic m p 4 rp hj⟩

variable [∀ r, Fintype (a r)]

theorem triple_semantics (e : w = (0,code s q x,code s p y)) (hq : q.Safe) (hp : p.Safe)
    (u : Bool) : Included u (triple m s w) ↔ q.Bag p := by
  obtain ⟨i,j,eq⟩ := triple_correct m s q p x y e
  rw [eq]
  cases u
  · exact (included_bag _ _ _ _ _).trans (Triple.ternary_transfer m q p hq hp).1
  · exact (included_set _ _ _ _ _).trans (Triple.ternary_transfer m q p hq hp).2

theorem triple_heavy (e : w = (0,code s q x,code s p y)) (hq : q.Safe) (hp : p.Safe)
    (n : ℕ) (bad : ¬ q.Bag p)
    (bound : ∀ (D : Type) [Fintype D] (d : Input a D), p.eval d < q.eval d → n < Fintype.card D) :
    Heavy n (triple m s w) := by
  obtain ⟨u,v,eq⟩ := triple_correct m s q p x y e
  rw [eq]
  apply heavy_of_raw
  · exact fun h => bad ((Triple.ternary_transfer m q p hq hp).2.mp h)
  · intro D _ d gap
    rw [eval_expand,eval_expand] at gap
    exact bound D _ gap

#print axioms triple_shape
#print axioms triple_semantics
#print axioms triple_heavy
end
end Bag.Effective.Flat
