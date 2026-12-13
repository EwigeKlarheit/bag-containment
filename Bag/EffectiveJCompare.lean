import Bag.EffectiveJFinite

namespace Bag.Effective.Flat
open J Raw.Corridor
open scoped Classical
noncomputable section

theorem decode_graph (n : ℕ) (d : DB) (h : Legal (n,[],d)) :
    ∃ g : Graph (Fin n), decoded bin true (Equiv.refl (Fin n)) d = table g := by
  let edge (x y : Fin n) := read true d (0,[x.val,y.val]) ≠ 0
  have swap (x y : Fin n) : edge x y → edge y x := by
    unfold edge; rw [(h _ x.isLt _ y.isLt).1]; exact id
  have irref (x : Fin n) : ¬ edge x x := fun e =>
    e ((h _ x.isLt _ x.isLt).2.resolve_left (not_not.mpr rfl))
  let g : Graph (Fin n) := ⟨edge,swap,irref⟩
  refine ⟨g,?_⟩
  funext r v
  have s := isSet_decoded bin (Equiv.refl (Fin n)) d r v
  unfold table
  split
  · rename_i k
    exact le_antisymm s (Nat.one_le_iff_ne_zero.mpr k)
  · rename_i k
    exact not_not.mp k

theorem encode_graph {A : Type} [Fintype A] (g : Graph A) :
    ∃ d : DB, Legal (Fintype.card A,[],d) ∧ decoded bin true (Fintype.equivFin A) d = table g := by
  let e := Fintype.equivFin A
  obtain ⟨d,hd⟩ := encode_db bin true e (table g) (by intro _ _ _; unfold table; split <;> omega)
  refine ⟨d,?_,hd⟩
  have atRow (x y : Fin (Fintype.card A)) : read true d (0,[x.val,y.val]) =
      if g.edge (e.symm x) (e.symm y) then 1 else 0 := by
    have f := congrFun (congrFun hd ()) (ends (e.symm x) (e.symm y))
    change read true d (0,[(e (e.symm x)).val,(e (e.symm y)).val]) = _ at f
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at f
    exact f
  intro i hi j hj
  constructor
  · exact (atRow ⟨i,hi⟩ ⟨j,hj⟩).trans
      ((if_congr ⟨g.swap _ _,g.swap _ _⟩ rfl rfl).trans (atRow ⟨j,hj⟩ ⟨i,hi⟩).symm)
  · by_cases hij : i = j
    · subst j; exact .inr ((atRow ⟨i,hi⟩ ⟨i,hi⟩).trans (if_neg (g.irref _)))
    · exact .inl hij

theorem Real.compared {q p : Raw.CQ binary} {w : Pair} (hw : Real q p w) :
    Compared w ↔ ∀ (D : Type) [Fintype D] (g : Graph D), q.eval (table g) ≤ p.eval (table g) := by
  obtain ⟨x,y,rfl⟩ := hw
  constructor
  · intro h D _ g
    obtain ⟨d,ok,hg⟩ := encode_graph g
    specialize h _ ok
    dsimp only at h
    rw [count_code _ _ q x (Fintype.equivFin D),count_code _ _ p y (Fintype.equivFin D),hg] at h
    exact h
  · rintro h ⟨n,r,d⟩ ok
    dsimp only
    cases r with
    | nil =>
      obtain ⟨g,hg⟩ := decode_graph n d ok
      rw [count_code bin true q x (Equiv.refl _),count_code bin true p y (Equiv.refl _),hg]
      exact h _ _
    | cons i r =>
      rw [empty_count bin true q x _ (by simp),empty_count bin true p y _ (by simp)]

def Undirected (w : Pair) : Prop :=
  ∃ q p, Real q p w ∧ Bright q ∧ Bright p

theorem hom_pair {q p : Raw.CQ binary} (hq : Bright q) (hp : Bright p) {w : Pair}
    (hw : Real q p w) :
    Compared w ↔ ∀ (D : Type) [Fintype D] (g : Graph D),
      homs (frame q hq) g ≤ homs (frame p hp) g := by
  simp only [hw.compared,hom_count]

#print axioms Real.compared
#print axioms hom_pair
end
end Bag.Effective.Flat
