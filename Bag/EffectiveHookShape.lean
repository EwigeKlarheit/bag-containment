import Bag.EffectiveHookHost
import Bag.EffectiveShape

namespace Bag.Effective.Sel
open Raw Corridor
open scoped Classical
noncomputable section
variable {R V Y : Type} {a : R → Type}
variable (m : Layout (Hub.ar (ar a))) (q : CQ (ar a))

def joined (_b : Edges (V ⊕ Y)) (v : V) : Arc (V ⊕ (Y ⊕ Unit)) :=
  ⟨(),ends (.inl v) (.inr (.inr ()))⟩

theorem wired_body : (wired m q).body =
    (net m q).body.map (Atom.rename (Sum.map id Sum.inl)) ++
      (tags q).map (joined (net m q).body) := by
  simp only [wired,Open.close,Open.join,hooks,List.map_map]
  congr 1
  apply List.map_congr_left
  intro v _
  apply congrArg (Atom.mk ())
  funext i; cases i <;> rfl

theorem joined_nd (b : Edges (V ⊕ Y)) (l : List V) (h : b.Nodup) (k : l.Nodup) :
    (b.map (Atom.rename (Sum.map id Sum.inl)) ++ l.map (joined b)).Nodup := by
  refine List.nodup_append.mpr ⟨h.map (Painted.mono _
    (Sum.map_injective.mpr ⟨Function.injective_id,Sum.inl_injective⟩)),k.map ?_,?_⟩
  · intro v w e
    exact Sum.inl.inj (congrArg (fun u : Arc _ => u.args false) e)
  · rintro _ hp _ hu rfl
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨v,_,e⟩ := List.mem_map.mp hu
    have neq : Sum.inr (Sum.inr ()) = Sum.map id Sum.inl (t.args true) :=
      congrArg (fun u : Arc _ => u.args true) e
    cases h : t.args true <;> rw [h] at neq <;> cases neq

theorem joined_asymm {n : ℕ} (b : Edges (V ⊕ Y)) (l : List V)
    (s : V ⊕ Y → Shade n) (p : Painted s b) :
    let a := b.map (Atom.rename (Sum.map id Sum.inl)) ++ l.map (joined b)
    ∀ x y, directed a x y → ¬ directed a y x := by
  let r : V ⊕ Y ⊕ Unit → ℕ := Sum.elim (fun v => (s (.inl v)).l)
    (Sum.elim (fun w => (s (.inr w)).l) (fun _ => 5))
  let a := b.map (Atom.rename (Sum.map id Sum.inl)) ++ l.map (joined b)
  have up {x y} (e : directed a x y) : r x < r y := by
    obtain ⟨u,hu,rfl,rfl⟩ := e
    rcases List.mem_append.mp hu with h|h
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      have eq (x : V ⊕ Y) : r (Sum.map id Sum.inl x) = (s x).l := by cases x <;> rfl
      simp only [Atom.rename,Function.comp_apply,eq,p.orient t ht]
      omega
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
      exact Nat.lt_succ_of_le (s (.inl v)).height
  exact fun _ _ h k => (up h).asymm (up k)

theorem wired_connected (hs : q.Safe) : Connected (wired m q).body := by
  let p := Hub.star (strip q)
  let f := fun t : Raw.Atom (Hub.ar (ar a)) p.V => Gadget.wire (branch m t.sym) t.args
  let C := fun (t : Raw.Atom (Hub.ar (ar a)) p.V) (x : p.V → Bool) =>
    ∀ i j, x (t.args i) = x (t.args j)
  refine ⟨⟨.inl (.inl ())⟩,?_⟩
  intro x e
  rw [wired_body] at e
  let y := x ∘ Sum.inl
  let z := x ∘ Sum.inr ∘ Sum.inl
  have lock := lock_each f p.body C (lock_piece m) y z (by
    intro u hu
    have eq : Sum.elim y z = x ∘ Sum.map id Sum.inl := by funext i; cases i <;> rfl
    exact (congrFun eq (u.args false)).trans ((e _ (List.mem_append_left _ (List.mem_map_of_mem hu))).trans (congrFun eq (u.args true)).symm))
  let c := x (.inr (.inr ()))
  have linked (i : Unit ⊕ q.V) (hi : i ∈ tags q) : y i = c :=
    e _ (List.mem_append_right _ (List.mem_map_of_mem hi))
  have eq (v : p.V) : y v = c := by
    rcases v with (⟨⟩|i)
    · exact linked _ List.mem_cons_self
    · obtain ⟨u,hu,j,rfl⟩ := hs i
      cases h : marker u with
      | none =>
        have mem : u ∈ (strip q).body := List.mem_filter.mpr ⟨hu,by simp [h]⟩
        exact (lock.1 (Hub.tag u) (List.mem_map_of_mem mem) (.inr j) (.inl ())).trans
          (linked _ List.mem_cons_self)
      | some w =>
        have he : u.args j = w := by
          rcases u with ⟨(_|_)|_,k⟩ <;> simp [marker] at h
          change Unit at j
          cases j
          exact h
        rw [he]
        exact linked _ (List.mem_cons_of_mem _ (List.mem_map_of_mem
          (List.mem_filterMap.mpr ⟨u,hu,h⟩)))
  have fixed (i : (wired m q).V) : x i = c := by
    rcases i with i|j|⟨⟩
    · exact eq i
    · exact lock.2 c eq j
    · rfl
  exact fun i j => (fixed i).trans (fixed j).symm

structure Simple (p : CQ binary) : Prop where
  safe : p.Safe
  weak : Connected p.body
  nd : p.body.Nodup
  asymmetric : ∀ x y, directed p.body x y → ¬ directed p.body y x
  loopless : ∀ x, ¬ directed p.body x x

theorem wired_simple (h : 0 < m.h) (s : q.Safe) (d : (points q).Nodup) :
    Simple (wired m q) := by
  have c := wired_connected m q s
  have nd : (tags q).Nodup :=
    List.nodup_cons.mpr ⟨by simp,d.map Sum.inr_injective⟩
  obtain ⟨u,hu⟩ := paint_expand m h (Hub.star (strip q))
  have asy : ∀ x y, directed (wired m q).body x y → ¬ directed (wired m q).body y x := by
    rw [wired_body]
    exact joined_asymm _ _ u hu
  refine ⟨Connected.safe c ⟨.inl (.inl ()),.inr (.inr ()),by intro eq; cases eq⟩,c,?_,asy,
    fun x a => asy x x a a⟩
  rw [wired_body]
  exact joined_nd _ _ hu.nd nd

#print axioms wired_simple
end
end Bag.Effective.Sel
