import Bag.EffectiveTripleBase
import Bag.RawRegular

/- A compositional distinctness certificate. P overestimates the possible
   first / last endpoint pairs of rows having both endpoints exposed.
   Thus disjoint P's imply disjoint lists after private renaming. -/
namespace Bag.Raw.Triple
open scoped Classical
noncomputable section
variable {V W J R : Type} {a : R → Type} {b : ℕ}

def Clean (q : Open ternary V) (P : V → V → Prop) :=
  q.Regular ∧ q.body.Nodup ∧ ∀ u ∈ q.body, ∀ i j,
    u.args 0 = .inl i → u.args 2 = .inl j → P i j

abbrev Fresh (q : Open ternary V) := Clean q (fun _ _ => False)

theorem rename_inj (f : V → W) (h : Function.Injective f) :
    Function.Injective (Atom.rename (ar:=ternary) f) := by
  rintro ⟨⟨⟩,g⟩ ⟨⟨⟩,k⟩ e
  have eq : g = k := funext fun i => h (congrArg (fun t : Atom ternary W => t.args i) e)
  rw [eq]

theorem cross {I K : Type} {u : V ⊕ I} {w : V ⊕ K}
    (h : Sum.map id (@Sum.inl I K) u = Sum.map id (@Sum.inr I K) w) :
    ∃ i, u = .inl i ∧ w = .inl i := by
  cases u <;> cases w <;> simp_all

theorem exposed {I K : Type} {u : V ⊕ I} {i : V} (f : I → K)
    (h : Sum.map id f u = .inl i) : u = .inl i := by
  cases u <;> simp_all

theorem Clean.join {q r : Open ternary V} {P Q : V → V → Prop}
    (p : Clean q P) (h : Clean r Q) (ne : ∀ i j, P i j → Q i j → False) :
    Clean (q.join r) (fun i j => P i j ∨ Q i j) := by
  have f := rename_inj _ (Function.injective_id.sumMap
    (Sum.inl_injective (α:=q.Y) (β:=r.Y)) (α:=V))
  have g := rename_inj _ (Function.injective_id.sumMap
    (Sum.inr_injective (α:=q.Y) (β:=r.Y)) (α:=V))
  refine ⟨p.1.join h.1,List.nodup_append.mpr ⟨p.2.1.map f,h.2.1.map g,?_⟩,?_⟩
  · intro u hu v hv e
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hu
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    have same (i : Fin 3) : Sum.map id (@Sum.inl q.Y r.Y) (s.args i) =
        Sum.map id (@Sum.inr q.Y r.Y) (t.args i) :=
      congrArg (fun u : Atom ternary _ => u.args i) e
    obtain ⟨i,l,r⟩ := cross (same 0)
    obtain ⟨j,k,d⟩ := cross (same 2)
    exact ne i j (p.2.2 s hs _ _ l k) (h.2.2 t ht _ _ r d)
  · intro u hu i j e t
    rcases List.mem_append.mp hu with hl|hr
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hl
      exact .inl (p.2.2 s hs i j (exposed _ e) (exposed _ t))
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
      exact .inr (h.2.2 s hs i j (exposed _ e) (exposed _ t))

theorem Clean.hide [Fintype J] {q : Open ternary (V ⊕ J)} {P : (V ⊕ J) → (V ⊕ J) → Prop}
    (h : Clean q P) (ne : ∀ i j, ¬ P (.inl i) (.inl j)) : Fresh (hide q) := by
  let e := Equiv.sumAssoc V J q.Y
  refine ⟨Body.Regular.rename h.1 e.injective,h.2.1.map (rename_inj _ e.injective),?_⟩
  intro u hu i j a b
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hu
  exact ne i j (h.2.2 s hs _ _ (e.injective a) (e.injective b))

theorem Fresh.join {q r : Open ternary V} (h : Fresh q) (g : Fresh r) :
    Fresh (q.join r) := by
  have t := Clean.join h g (fun _ _ p => p.elim)
  simpa only [Fresh,or_self] using t

theorem row_inj {u v w : V} (a : u ≠ v) (b : u ≠ w) (c : v ≠ w) :
    Function.Injective (row u v w).args := by
  intro i j e
  fin_cases i <;> fin_cases j <;> simp_all [row,vec,Ne.symm a,Ne.symm b,Ne.symm c]

theorem clean_one {u v w : V} (a : u ≠ v) (b : u ≠ w) (c : v ≠ w) :
    Clean (one u v w) (fun i j => i = u ∧ j = w) := by
  refine ⟨?_,List.nodup_singleton _,?_⟩
  · intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact row_inj (fun e => a (Sum.inl.inj e)) (fun e => b (Sum.inl.inj e))
      (fun e => c (Sum.inl.inj e))
  · intro t ht i j e f
    obtain rfl := List.mem_singleton.mp ht
    exact ⟨(Sum.inl.inj e).symm,(Sum.inl.inj f).symm⟩

theorem fresh_tag (w : Word b) (u : V) : Fresh (tag w u) := by
  refine ⟨?_,List.nodup_ofFn.mpr ?_,?_⟩
  · intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    apply row_inj
    · unfold start; split <;> intro e <;> cases e
    · intro e; cases e
    · unfold start; split
      · intro e; cases e
      · intro e
        have := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj e))
        simp only at this
        omega
  · intro i j e
    exact Sum.inl.inj (Sum.inr.inj
      (congrArg (fun t : Atom ternary (V ⊕ Aux w) => t.args 2) e))
  · intro t ht i j e
    obtain ⟨l,rfl⟩ := List.mem_ofFn.mp ht
    cases e

theorem fresh_value (w : Word b) (x : V) : Fresh (value w x) := by
  unfold value
  refine Clean.hide (Clean.join (Clean.hide (clean_one ?_ ?_ ?_) ?_) (fresh_tag _ _) ?_) ?_
  all_goals simp

theorem fresh_pair (w : Word b) {x y : V} (e : x ≠ y) : Fresh (pair w x y) := by
  unfold pair
  refine Clean.hide (Clean.join (clean_one ?_ ?_ ?_) (fresh_tag _ _) ?_) ?_
  all_goals simp [e]

theorem fresh_chain (l r : Word b) {x y z : V} (e : x ≠ y) (f : y ≠ z) :
    Fresh (chain l r x y z) := by
  unfold chain
  refine Clean.hide (Clean.join
    (Clean.join (clean_one ?_ ?_ ?_) (fresh_tag _ _) ?_)
    (Clean.join (clean_one ?_ ?_ ?_) (Clean.join (clean_one ?_ ?_ ?_) (fresh_tag _ _) ?_) ?_)
    ?_) ?_
  all_goals simp [e,Ne.symm f]
  
theorem fresh_branch (m : Layout a) (t : R) : Fresh (branch m t) := by
  unfold branch
  refine Fresh.join (Fresh.join (fresh_value _ _) (fresh_value _ _)) ?_
  dsimp only
  split
  · exact fresh_pair _ (m.xy t)
  · exact Fresh.join (fresh_value _ _) (fresh_chain _ _ (m.xy t) (m.yz t))

theorem Fresh.wire {q : Open ternary V} (h : Fresh q) {f : V → W}
    (inj : Function.Injective f) : Fresh (Gadget.wire q f) := by
  have g := inj.sumMap (Function.injective_id (α:=q.Y))
  refine ⟨Body.Regular.rename h.1 g,h.2.1.map (rename_inj _ g),?_⟩
  intro u hu i j a b
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hu
  have ex (r : Fin 3) (k : W) (p : (s.rename (Sum.map f id)).args r = .inl k) :
      ∃ v, s.args r = .inl v := by
    change Sum.map f id (s.args r) = _ at p
    cases e : s.args r <;> simp_all
  obtain ⟨x,hx⟩ := ex 0 _ a
  obtain ⟨z,hz⟩ := ex 2 _ b
  exact h.2.2 s hs _ _ hx hz

theorem fresh_each (m : Layout a) {l : Body a V} (h : Body.Regular l) :
    Fresh (Open.each (fun t : Atom a V => Gadget.wire (branch m t.sym) t.args) l) := by
  induction l with
  | nil => exact ⟨Open.regular_unit, List.nodup_nil,fun _ e => (List.not_mem_nil e).elim⟩
  | cons t l ih =>
    exact Fresh.join ((fresh_branch m t.sym).wire (h t List.mem_cons_self))
      (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem regular (m : Layout a) (q : CQ a) (hq : q.Regular) :
    (Gadget.expand (branch m) q).Regular := (fresh_each m hq).1

theorem nodup (m : Layout a) (q : CQ a) (hq : q.Regular) :
    (Gadget.expand (branch m) q).body.Nodup := (fresh_each m hq).2.1

theorem positive (m : Layout a) (q : CQ a) :
    (Gadget.expand (branch m) q).Positive := fun _ _ => ⟨0⟩

#print axioms regular
#print axioms nodup
#print axioms positive
end
end Bag.Raw.Triple
