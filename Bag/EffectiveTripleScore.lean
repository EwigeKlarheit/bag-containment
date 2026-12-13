import Bag.EffectiveTriplePath

namespace Bag.Raw.Triple
open scoped Classical
noncomputable section
variable {D P V : Type} {b : ℕ} (s : Network D P b)

def Hit (w : Word b) (u v z : Node D P b) : Prop :=
  ∃ (a : D) (p : P), v = .inl a ∧ z = port p ∧ s.feed u a p ∧ s.code p = w

theorem port_inj : Function.Injective (port (D:=D) (P:=P) (b:=b)) :=
  fun _ _ e => congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj e))

theorem hit_at (w : Word b) (u : Node D P b) (v : D) (p : P) :
    Hit s w u (.inl v) (port p) ↔ s.feed u v p ∧ s.code p = w := by
  constructor
  · rintro ⟨a,t,h,e,r⟩
    obtain rfl := Sum.inl.inj h
    obtain rfl := port_inj e
    exact r
  · exact fun h => ⟨v,p,rfl,rfl,h⟩

theorem edge_at (u : Node D P b) (v : D) (p : P) :
    Edge s u (.inl v) (port p) ↔ s.feed u v p := by
  constructor
  · rintro ⟨t,e,r⟩
    obtain rfl := port_inj e
    exact r
  · exact fun h => ⟨p,rfl,h⟩

variable [Fintype D] [Fintype P]

theorem test (w : Word b) (u v : Node D P b) (x : V → Node D P b) (t : V) :
    table s () (vec u v (x t)) * (tag w t).eval (table s) x =
      if Hit s w u v (x t) then 1 else 0 := by
  change (if Edge s u v (x t) then 1 else 0) * _ = _
  by_cases h : Edge s u v (x t)
  · rw [if_pos h,one_mul]
    rcases v with a|⟨p,i⟩|k
    · obtain ⟨p,e,f⟩ := h
      rw [tag_port s _ _ _ p e,e,hit_at, and_iff_right f]; split_ifs <;> rfl
    · have t' : 1 < height (x t) := by rw [(step s h).1]; simp [height]
      rw [tag_short s w t x t',if_neg]
      rintro ⟨_,_,h,_⟩; cases h
    · exact False.elim h
  rw [if_neg h,zero_mul,if_neg]
  rintro ⟨a,p,rfl,e,f,_⟩
  exact h ⟨p,e,f⟩

theorem eval_value (w : Word b) (i : V) (x : V → Node D P b) :
    (value w i).eval (table s) x =
      ∑ uv : Node D P b × Node D P b, if Hit s w uv.2 (x i) uv.1 then 1 else 0 := by
  rw [value,eval_hide_unit,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Open.eval_join,eval_hide_unit,Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [eval_one]
  exact test s w u (x i) (Sum.elim x fun _ : Unit => z) (.inr ())

theorem eval_pair (w : Word b) (i j : V) (x : V → Node D P b) :
    (pair w i j).eval (table s) x =
      ∑ z : Node D P b, if Hit s w (x i) (x j) z then 1 else 0 := by
  rw [pair,eval_hide_unit]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Open.eval_join,eval_one]
  exact test s w (x i) (x j) (Sum.elim x fun _ : Unit => z) (.inr ())

def Match (l r : Word b) (u v z : Node D P b) (p : Node D P b × Node D P b) :=
  Hit s l u v p.1 ∧ Edge s p.1 v p.2 ∧ Hit s r z v p.2

theorem eval_chain (l r : Word b) (i j k : V) (x : V → Node D P b) :
    (chain l r i j k).eval (table s) x = ∑ uv,
      if Match s l r (x i) (x j) (x k) uv then 1 else 0 := by
  rw [chain,eval_hide_bool,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [Open.eval_join,eval_one]
  let f := Sum.elim x (ends u v)
  rw [test s l (f (.inl i)) (f (.inl j)) f (.inr false),
      test s r (f (.inl k)) (f (.inl j)) f (.inr true)]
  change (if Hit s l (x i) (x j) u then 1 else 0) *
    ((if Edge s u (x j) v then 1 else 0) * (if Hit s r (x k) (x j) v then 1 else 0)) =
      if Match s l r (x i) (x j) (x k) (u,v) then 1 else 0
  unfold Match; dsimp only
  split_ifs <;> first | rfl | tauto

#print axioms eval_value
#print axioms eval_pair
#print axioms eval_chain
end
end Bag.Raw.Triple
