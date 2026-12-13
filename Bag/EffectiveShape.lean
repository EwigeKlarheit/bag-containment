import Bag.EffectiveConnect
import Bag.EffectiveGirth
import Bag.EffectiveBinary

namespace Bag.Raw.Corridor
open scoped Classical
noncomputable section

structure Shape (g : ℕ) (q : CQ binary) : Prop where
  safe : q.Safe
  weak : Connected q.body
  simple : q.body.Nodup
  asymm : ∀ x y, directed q.body x y → ¬ directed q.body y x
  loopless : ∀ x, ¬ directed q.body x x
  five : ∃ l : q.V → Fin 5, ∀ x y, directed q.body x y →
    (l y).val = (l x).val + 1
  short : ∀ x y z w, directed q.body x y → directed q.body y z → ¬ directed q.body z w
  girth : GirthAbove q.body g

theorem Connected.safe {q : CQ binary} (hc : Connected q.body)
    (ne : ∃ i j : q.V, i ≠ j) : q.Safe := by
  intro v
  by_contra h
  let x : q.V → Bool := fun i => decide (i = v)
  have eq : Agree q.body x := by
    intro u hu
    have a (i : Bool) : u.args i ≠ v := fun e => h ⟨u,hu,i,e⟩
    simp [x,a]
  obtain ⟨i,j,hij⟩ := ne
  have e (z : q.V) : z = v := of_decide_eq_true
    ((hc.2 x eq z v).trans (decide_eq_true (Eq.refl v)))
  exact hij ((e i).trans (e j).symm)

theorem shape {R : Type} {a : R → Type} (g : ℕ)
    (m : Layout (Hub.ar a)) (hm : g < m.h) (q : CQ a)
    (hs : q.Safe) (hp : q.Positive) (he : q.body ≠ []) :
    Shape g (Gadget.expand (branch m) (Hub.star q)) := by
  let p := Gadget.expand (branch m) (Hub.star q)
  have c := connected m q hs
  obtain ⟨s,h⟩ := paint_expand m (by omega) (Hub.star q)
  have ne : ∃ i j : p.V, i ≠ j := by
    obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ he
    obtain ⟨i⟩ := hp u hu
    exact ⟨.inl (.inl ()),.inl (.inr (u.args i)),by intro eq; cases eq⟩
  refine ⟨Connected.safe c ne,c,h.nd,fun _ _ => h.asymmetric,fun x e => h.asymmetric e e,
    ⟨fun v => ⟨(s v).l, Nat.lt_succ_of_le (s v).height⟩,fun _ _ e => (h.up e).1⟩,
    fun _ _ _ _ => h.no_three,?_⟩
  exact fun k hk f e t => lt_of_le_of_lt (by unfold len; omega) (h.girth k hk f e t)

#print axioms shape
end
end Bag.Raw.Corridor

namespace Bag.Effective.Flat
open Raw.Corridor
noncomputable section

def DirectedPair (g : ℕ) (w : Pair) :=
  ∃ q p : Raw.CQ binary, Real q p w ∧ Shape g q ∧ Shape g p

theorem drawn (g : ℕ) (w : Pair) (h : Drawing (g+1) w) : DirectedPair g w := by
  obtain ⟨z,v,rfl⟩ := h
  exact ⟨_,_,graph_eq _ _,shape _ _ (Nat.lt_succ_self g) _ v.1.1.1 v.1.1.2.1 v.2.1,
    shape _ _ (Nat.lt_succ_self g) _ v.1.2.1 v.1.2.2.1 v.2.2⟩

theorem directed_hard (g : ℕ) (p : ℕ → Prop) (hp : REPred p) :
    ∃ f : ℕ → Pair, Primrec f ∧ ∀ n, DirectedPair g (f n) ∧
      (Included false (f n) ↔ ¬ p n) ∧ (Included true (f n) ↔ ¬ p n) := by
  obtain ⟨f,hf,t⟩ := drawings_hard (g+1) p hp
  exact ⟨f,hf,fun n => ⟨drawn _ _ (t n).1,(t n).2⟩⟩

theorem directed_nonRE (g : ℕ) (s : Bool) (p : Pair → Prop)
    (ok : ∀ w, DirectedPair g w → (Included false w ↔ Included true w) →
      (p w ↔ Included s w)) : ¬ REPred p :=
  drawings_nonRE (g+1) s p (fun w h => ok w (drawn _ _ h))

theorem directed_undecidable (g : ℕ) (s : Bool) (p : Pair → Prop)
    (ok : ∀ w, DirectedPair g w → (Included false w ↔ Included true w) →
      (p w ↔ Included s w)) : ¬ ComputablePred p :=
  fun h => directed_nonRE g s p ok h.to_re

#print axioms drawn
#print axioms directed_hard
#print axioms directed_nonRE
#print axioms directed_undecidable
end
end Bag.Effective.Flat
