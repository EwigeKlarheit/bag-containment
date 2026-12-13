import Bag.EffectiveWidthOpen
import Bag.EffectiveGridSyntax

namespace Bag.Effective.Mesh.Grid
open Raw Raw.Width Finset
open scoped Classical
noncomputable section
variable {V J I W : Type} {k d : ℕ}

theorem open_bind [Fintype J] {q : Open ar (V ⊕ J)} (h : OpenPath q k)
    (le : Fintype.card J + k ≤ d) : OpenPath (bind q) d := by
  obtain ⟨B,w,all,span,cover⟩ := h
  refine ⟨fun i => univ.disjSum (B i),?_,?_,?_,?_⟩
  · intro i
    change ((univ : Finset J).disjSum (B i)).card ≤ d
    rw [card_disjSum,card_univ]
    exact (Nat.add_le_add_left (w i) _).trans le
  · rintro (v|v)
    · exact ⟨0,inl_mem_disjSum.mpr (mem_univ _)⟩
    · obtain ⟨i,hi⟩ := all v
      exact ⟨i,inr_mem_disjSum.mpr hi⟩
  · rintro i j t a b (v|v) hi ht
    · exact inl_mem_disjSum.mpr (mem_univ _)
    · exact inr_mem_disjSum.mpr (span i j t a b v (inr_mem_disjSum.mp hi) (inr_mem_disjSum.mp ht))
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    obtain ⟨i,hi⟩ := cover v hv
    refine ⟨i,?_⟩
    intro j
    have hj := hi j
    change Free ((univ : Finset J).disjSum (B i)) (Equiv.sumAssoc _ _ _ (v.args j))
    cases e : v.args j with
    | inl p =>
      cases p with
      | inl => trivial
      | inr => exact inl_mem_disjSum.mpr (mem_univ _)
    | inr =>
      rw [e] at hj
      exact inr_mem_disjSum.mpr hj

theorem open_lead {q : Open ar V} (a : Atom ar V) (h : OpenPath q k) :
    OpenPath (lead a q) k := by
  obtain ⟨B,w,all,span,cover⟩ := h
  refine ⟨B,w,all,span,?_⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hu
  · exact ⟨0,fun _ => trivial⟩
  · exact cover u hu

theorem open_single (a : Atom ar V) : OpenPath (single a) k :=
  open_lead _ OpenPath.unit

variable (b : Plan I W) (idx : List I → ℕ)

theorem open_pick (t r : V) : OpenPath (rPick t r) 1 :=
  open_bind (k:=0) (open_single _) (by simp)

theorem open_diag (t : V) : OpenPath (rDiag b t) 2 :=
  open_bind (open_lead _ ((open_pick _ _).power _)) (by simp)

theorem open_pull (t r : V) : OpenPath (rPull t r) 2 :=
  open_bind (open_lead _ (open_bind (k:=0) (d:=1) (open_single _) (by simp))) (by simp)

theorem open_push (r : V) : OpenPath (rPush r) 3 :=
  open_bind (open_lead _ (open_bind (k:=0) (d:=1) (open_single _) (by simp))) (by simp)

theorem open_p (t z : V) (l : List I) : OpenPath (rP idx t z l) 0 :=
  open_lead _ ((open_single _).power _)

theorem open_n (r z : V) (l : List I) : OpenPath (rN idx r z l) 0 :=
  open_lead _ ((open_single _).power _)

theorem open_chain (r : V) (l : List I) : OpenPath (rChain idx r l) 2 :=
  open_bind (open_lead _ (((open_single _).power _).join
    (open_bind (d:=1) (open_n idx _ _ _) (by simp)))) (by simp)

theorem open_plus (t r : V) (l : List I) : OpenPath (rPlus b idx t r l) 3 :=
  ((open_bind (d:=3) (open_p idx _ _ _) (by simp)).join
    ((open_bind (open_lead _ (open_p idx _ _ _)) (by simp)).power _)).join
    ((((open_pull _ _).mono (by decide)).power _).power _)

theorem open_minus (t r : V) (l : List I) : OpenPath (rMinus b idx t r l) 3 :=
  (((open_chain idx _ _).mono (by decide)).join
    ((open_bind (open_n idx _ _ _) (by simp)).power _)).join
    (((open_bind (k:=0) (open_single _) (by simp)).join ((open_push _).power _)).power _)

theorem open_right (t : V) : OpenPath (rRight b idx t) 4 := by
  apply open_bind (k:=3) _ (by simp)
  apply open_lead
  exact ((((open_single _).power _).join
    ((((open_pick _ _).mono (by decide)).power _).power _))).join
    (OpenPath.each _ _ (open_plus b idx _ _)) |>.join (OpenPath.each _ _ (open_minus b idx _ _))

theorem open_square (c : V) : OpenPath (rSquare c) 4 :=
  open_bind (k:=0) (open_lead _ (open_single _)) (by simp)

theorem path_rhs : Width.Path (rhs b idx).body 6 := by
  apply OpenPath.close (k:=4) _ (by simp)
  apply open_lead
  exact ((((open_diag b _).mono (by decide)).join (open_square _)).join
    (((open_diag b _).mono (by decide)).power _)).join (open_right b idx _)

#print axioms open_bind
#print axioms path_rhs
end
end Bag.Effective.Mesh.Grid
