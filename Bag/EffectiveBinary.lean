import Bag.EffectiveEnvelope

namespace Bag.Effective.Flat
open Raw.Corridor Reg Reg.Control
noncomputable section

def ink (k : ℕ) (d : Index) :=
  picture (signature d) (tableOf d) (tableOf_spec d) k

def Real (q p : Raw.CQ binary) (w : Pair) : Prop :=
  ∃ (x : Names q.V) (y : Names p.V), w = (0,code bin q x,code bin p y)

theorem Real.bag {q p : Raw.CQ binary} {w : Pair} (hw : Real q p w) :
    Included false w ↔ q.Bag p := by
  obtain ⟨x,y,rfl⟩ := hw
  exact included_bag _ _ _ _ _

theorem Real.set {q p : Raw.CQ binary} {w : Pair} (hw : Real q p w) :
    Included true w ↔ q.SetInput p := by
  obtain ⟨x,y,rfl⟩ := hw
  exact included_set _ _ _ _ _

theorem graph_eq (k : ℕ) (z : Syntax) :
    Real (ink k z.1 (lhs z)) (ink k z.1 (rhs z)) (graph k z) := by
  obtain ⟨x,y,h⟩ := flatten_eq z
  obtain ⟨i,hi⟩ := panel_eq _ _ (tableOf_spec z.1) k _ x
  obtain ⟨j,hj⟩ := panel_eq _ _ (tableOf_spec z.1) k _ y
  exact ⟨i,j,by rw [graph,h,canvases]; dsimp only; rw [hi,hj]; rfl⟩

def Usable (z : Syntax) := valid z ∧ (lhs z).body ≠ [] ∧ (rhs z).body ≠ []

theorem usable (b : Block) (n : ℕ) : Usable (query b n) := by
  refine ⟨valid_emit _ _,?_⟩
  unfold query
  rw [lhs_emit,rhs_emit]
  generalize decode _ _ = F
  constructor
  · apply List.length_pos_iff.mp
    exact lt_of_lt_of_eq (by positivity) (Raw.count_left F).symm
  · apply List.length_pos_iff.mp
    refine lt_of_lt_of_eq ?_ (Raw.count_right F).symm
    rw [Raw.count_left]; positivity

theorem graph_semantics (k : ℕ) (z : Syntax) (hz : Usable z) :
    (Included false (graph k z) ↔ bagBag z) ∧ (Included true (graph k z) ↔ bagBag z) := by
  have h := picture_transfer _ _ (tableOf_spec z.1) k (lhs z) (rhs z)
    hz.1.1.1 hz.1.2.1 hz.2.1 hz.2.2 hz.1.1.2.1
  exact ⟨(graph_eq k z).bag.trans h.1,(graph_eq k z).set.trans h.2⟩

def Drawing (k : ℕ) (w : Pair) := ∃ z, Usable z ∧ graph k z = w

theorem drawing_binary (k : ℕ) (w : Pair) (h : Drawing k w) :
    ∃ q p : Raw.CQ binary, Real q p w := by
  obtain ⟨z,_,rfl⟩ := h
  exact ⟨_,_,graph_eq k z⟩

theorem drawings (k : ℕ) (a : Cmd) :
    ∃ f : ℕ → Pair, Primrec f ∧ ∀ n, Drawing k (f n) ∧
      (Included false (f n) ↔ ¬ Terminates a n) ∧
      (Included true (f n) ↔ ¬ Terminates a n) := by
  obtain ⟨b,hb⟩ := compile_loop a
  refine ⟨fun n => graph k (query b (2^n)),(pr_graph k).comp ((pr_query b).comp pr_two),?_⟩
  intro n
  have h := graph_semantics k _ (usable b (2^n))
  have e := (query_bag b _).trans (not_congr (exact_simulation a b hb n))
  exact ⟨⟨_,usable b (2^n),rfl⟩,h.1.trans e,h.2.trans e⟩

theorem drawings_hard (k : ℕ) (p : ℕ → Prop) (hp : REPred p) :
    ∃ f : ℕ → Pair, Primrec f ∧ ∀ n, Drawing k (f n) ∧
      (Included false (f n) ↔ ¬ p n) ∧ (Included true (f n) ↔ ¬ p n) := by
  obtain ⟨a,ha⟩ := universal_reductions
  obtain ⟨g,hg,t⟩ := ha p hp
  obtain ⟨f,hf,v⟩ := drawings k a
  refine ⟨f ∘ g,hf.comp hg,fun n => ?_⟩
  obtain ⟨u,x,y⟩ := v (g n)
  exact ⟨u,x.trans (not_congr (t n)),y.trans (not_congr (t n))⟩

theorem drawings_nonRE (k : ℕ) (s : Bool) (p : Pair → Prop)
    (ok : ∀ w, Drawing k w → (Included false w ↔ Included true w) →
      (p w ↔ Included s w)) : ¬ REPred p := by
  obtain ⟨a,ha⟩ := universal_not_re
  obtain ⟨f,hf,h⟩ := drawings k a
  intro h'
  have pre : REPred (fun n => p (f n)) := Partrec.comp h' hf.to_comp
  apply ha
  refine pre.of_eq fun n => ?_
  obtain ⟨v,x,y⟩ := h n
  refine (ok _ v (x.trans y.symm)).trans ?_
  cases s
  · exact x
  · exact y

#print axioms graph_eq
#print axioms graph_semantics
#print axioms drawing_binary
#print axioms drawings_hard
#print axioms drawings_nonRE
end
end Bag.Effective.Flat
