import Bag.EffectiveJDraw
import Bag.EffectiveJTransfer

namespace Bag.Effective.Flat
open Raw Corridor J Reg Reg.Control
noncomputable section

theorem picture_compare {R : Type} {a : R → Type} [Fintype R] [∀ r, Fintype (a r)]
    (s : Schema a) (e : Envelope) (he : Covers s e) (q p : CQ a)
    (hq : q.Safe) (hp : p.Safe) (nq : q.body ≠ []) (np : p.body ≠ [])
    (pq : q.Positive) (pp : p.Positive)
    {w : Pair} (hw : Real (picture s e he 1 q) (picture s e he 1 p) w) :
    Undirected (mirror w) ∧ (Compared (mirror w) ↔ q.Bag p) := by
  let m := layout (cap s) (augment e) (cap_covers s e he) (fun _ => ⟨.inl ()⟩) 1
  have h := shape 0 m (Nat.lt_succ_self 0) q hq pq nq
  have k := shape 0 m (Nat.lt_succ_self 0) p hp pp np
  exact ⟨⟨_,_,hw.mirror,bright _ h,bright _ k⟩,
    hw.mirror.compared.trans (compare_star m _ _ hq hp nq np pq h.safe k.safe)⟩

theorem reflected {w : Pair} (h : Drawing 1 w) :
    Undirected (mirror w) ∧ (Compared (mirror w) ↔ Included false w) := by
  obtain ⟨z,u,rfl⟩ := h
  obtain ⟨ok,e⟩ := picture_compare _ _ (tableOf_spec z.1) (lhs z) (rhs z)
    u.1.1.1 u.1.2.1 u.2.1 u.2.2 u.1.1.2.1 u.1.2.2.1 (graph_eq 1 z)
  exact ⟨ok,e.trans (graph_semantics 1 z u).1.symm⟩

theorem undirected_hard (p : ℕ → Prop) (hp : REPred p) :
    ∃ f : ℕ → Pair, Primrec f ∧ ∀ n, Undirected (f n) ∧ (Compared (f n) ↔ ¬p n) := by
  obtain ⟨f,hf,t⟩ := drawings_hard 1 p hp
  refine ⟨mirror ∘ f,pr_mirror.comp hf,fun n => ?_⟩
  obtain ⟨u,x,_⟩ := t n
  exact ⟨(reflected u).1,(reflected u).2.trans x⟩

theorem undirected_nonRE (p : Pair → Prop)
    (ok : ∀ w, Undirected w → (p w ↔ Compared w)) : ¬ REPred p :=
  drawings_nonRE 1 false (fun w => p (mirror w)) (fun _ h _ =>
    (ok _ (reflected h).1).trans (reflected h).2) ∘
    (fun h : REPred p => Partrec.comp h pr_mirror.to_comp)

theorem undirected_undecidable (p : Pair → Prop)
    (ok : ∀ w, Undirected w → (p w ↔ Compared w)) : ¬ ComputablePred p :=
  fun h => undirected_nonRE p ok h.to_re

#print axioms picture_compare
#print axioms undirected_hard
#print axioms undirected_nonRE
#print axioms undirected_undecidable
end
end Bag.Effective.Flat
