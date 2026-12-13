import Bag.EffectiveGridSyntax

namespace Bag.Effective.Mesh.Grid
open Raw
open scoped Classical
noncomputable section

variable {V J I W D : Type} [Fintype D]
variable (d : Input ar D) (x : V → D)

theorem eval_bind [Fintype J] {U : Type} [Fintype U]
    (q : Open ar (V ⊕ J)) (e : (J → D) ≃ U) :
    (bind q).eval d x = ∑ y : U, q.eval d (Sum.elim x (e.symm y)) := by
  let g := fun z : U × (q.Y → D) =>
    Body.wt q.body d (Sum.elim (Sum.elim x (e.symm z.1)) z.2)
  rw [show (∑ y : U, q.eval d (Sum.elim x (e.symm y))) = ∑ z, g z from
    (Fintype.sum_prod_type g).symm]
  let r : ((bind q).Y → D) ≃ U × (q.Y → D) :=
    (Equiv.sumArrowEquivProdArrow J q.Y D).trans
      (Equiv.prodCongr e (Equiv.refl _))
  refine Fintype.sum_equiv r _ g fun y => ?_
  simp only [bind,Body.wt_rename,g]
  change _ = Body.wt q.body d (Sum.elim (Sum.elim x (e.symm (e (y ∘ Sum.inl)))) (y ∘ Sum.inr))
  rw [Equiv.symm_apply_apply]
  congr 1
  funext v; rcases v with (_|_)|_ <;> rfl

theorem eval_bind_unit (q : Open ar (V ⊕ Unit)) :
    (bind q).eval d x = ∑ y : D, q.eval d (Sum.elim x fun _ => y) :=
  eval_bind d x q (Equiv.funUnique _ _)

def sides (D : Type) : (Bool → D) ≃ D × D where
  toFun f := (f false,f true)
  invFun p := pair p.1 p.2
  left_inv f := by funext i; cases i <;> rfl
  right_inv _ := rfl

theorem eval_bind_bool (q : Open ar (V ⊕ Bool)) :
    (bind q).eval d x = ∑ a, ∑ c, q.eval d (Sum.elim x (pair a c)) := by
  rw [eval_bind d x q (sides D), Fintype.sum_prod_type]; rfl

theorem eval_lead (u : Atom ar V) (q : Open ar V) :
    (lead u q).eval d x = d u.sym (x ∘ u.args) * q.eval d x := by
  rw [Open.eval, Open.eval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [lead, Body.wt, List.map_cons, List.prod_cons]
  rfl

theorem eval_single (u : Atom ar V) :
    (single u).eval d x = d u.sym (x ∘ u.args) := by
  rw [single, eval_lead, Open.eval_unit, mul_one]

omit [Fintype D] in
theorem wt_flatMap (f : J → Body ar V) (l : List J) :
    Body.wt (l.flatMap f) d x = (l.map fun j => Body.wt (f j) d x).prod := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, Body.wt_append, ih]; rfl

omit [Fintype D] in
theorem pair_at (u v : V) (j : Bool) :
    x (pair u v j) = pair (x u) (x v) j := congrFun (map_pair x u v) j

omit [Fintype D] in
theorem tri_at (u v w : V) (j : Fin 3) :
    x (tri u v w j) = tri (x u) (x v) (x w) j := congrFun (map_tri x u v w) j

variable (b : Plan I W) (idx : List I → ℕ) (f : W → V) (t r : V)

omit [Fintype D] in
theorem wt_rLeaf (l : List I) :
    Body.wt (rLeaf b idx f t l) d x =
      leaf b (slice idx d (x t)) (x r, x ∘ f) l := by
  simp only [rLeaf, Body.wt, List.map_append, List.map_replicate, List.map_cons, List.map_nil,
    List.map_map, List.prod_append, List.prod_replicate, List.prod_cons, List.prod_nil,
    mul_one, P0, P1, G, pair_at, Function.comp_def, leaf, slice]

omit [Fintype D] in
theorem wt_rTree (l : List I) :
    Body.wt (rTree b f t r l) d x =
      tree b (slice idx d (x t)) (x r, x ∘ f) l := by
  induction l with
  | nil => simp only [rTree, Body.wt, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, B, pair_at, Function.comp_def, tree, slice, Function.comp_apply]
  | cons i l ih =>
    rw [rTree, Body.wt_append, ih, tree]
    simp only [Body.wt, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, K, L, tri_at, Function.comp_def, slice, Function.comp_apply]

omit [Fintype D] in
theorem wt_rTwig (l : List I) :
    Body.wt (rTwig b idx f t r l) d x =
      twig b (slice idx d (x t)) (x r, x ∘ f) l := by
  rw [rTwig, Body.wt_append, wt_rTree d x b idx, twig]
  simp only [Body.wt, List.map_append, List.map_replicate, List.map_cons, List.map_nil,
    List.prod_append, List.prod_replicate, List.prod_cons, List.prod_nil,
    mul_one, N0, N1, pair_at, Function.comp_def, slice]

omit [Fintype D] in
theorem wt_rBody :
    Body.wt (rBody b idx f t r) d x =
      row b (slice idx d (x t)) (x r, x ∘ f) := by
  simp only [rBody, Body.wt_append, wt_flatMap, wt_rLeaf d x b idx f t r, wt_rTwig, row]
  simp only [Body.wt, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, T, M, pair_at, tri_at, Function.comp_def, slice, List.map_map]

theorem eval_rRow [Fintype W] :
    (rRow b idx t).eval d x = ∑ u, row b (slice idx d (x t)) u := by
  let e : ((rRow b idx t).Y → D) ≃ Assign W D :=
    (Equiv.sumArrowEquivProdArrow Unit W D).trans
      (Equiv.prodCongr (Equiv.funUnique _ _) (Equiv.refl _))
  refine Fintype.sum_equiv e _ _ fun y => ?_
  change Body.wt (rBody b idx _ _ _) d (Sum.elim x y) = _
  rw [wt_rBody]; rfl

theorem eval_rPick :
    (rPick t r).eval d x = pick (slice idx d (x t)) (x r) := by
  simp only [rPick, eval_bind_unit, eval_single, M, Function.comp_def, tri_at,
    Sum.elim_inl, Sum.elim_inr, pick, slice]

theorem eval_rDiag : (rDiag b t).eval d x = diagonal b (slice idx d (x t)) := by
  simp only [rDiag, eval_bind_unit, eval_lead, Open.eval_power, eval_rPick (idx:=idx),
    T, Function.comp_def, pair_at, Sum.elim_inl, Sum.elim_inr, diagonal, slice]

theorem eval_rPull :
    (rPull t r).eval d x = pull (slice idx d (x t)) (x r) := by
  simp only [rPull, eval_bind_unit, eval_lead, eval_single, M, G, Function.comp_def, tri_at,
    pair_at, Sum.elim_inl, Sum.elim_inr, pull, slice]

theorem eval_rPush :
    (rPush r).eval d x = push (slice idx d (x t)) (x r) := by
  simp only [rPush, eval_bind_bool, eval_bind_unit, eval_lead, eval_single, K, L,
    Function.comp_def, tri_at, Sum.elim_inl, Sum.elim_inr, push, slice]
  rfl

theorem eval_rP (z : V) (l : List I) :
    (rP idx t z l).eval d x = (slice idx d (x t)).P l (x z) := by
  simp only [rP, eval_lead, Open.eval_power, eval_single, P1, P0,
    Function.comp_def, pair_at, slice]
  exact mul_comm _ _

theorem eval_rN (z : V) (l : List I) :
    (rN idx r z l).eval d x = (slice idx d (x t)).N l (x r) (x z) := by
  simp only [rN, eval_lead, Open.eval_power, eval_single, N1, N0,
    Function.comp_def, pair_at, slice]
  exact mul_comm _ _

theorem eval_rChain (l : List I) :
    (rChain idx r l).eval d x = chain (slice idx d (x t)) (x r) l := by
  simp only [rChain, eval_bind_unit, eval_lead, Open.eval_join, Open.eval_power,
    eval_single, rN, N1, N0, Function.comp_def, pair_at,
    Sum.elim_inl, Sum.elim_inr, chain, slice]
  simp only [mul_comm, mul_assoc]

theorem eval_rPlus (l : List I) :
    (rPlus b idx t r l).eval d x = plus b (slice idx d (x t)) (x r) l := by
  simp only [rPlus, Open.eval_join, Open.eval_power, eval_bind_unit, eval_lead,
    eval_rP, eval_rPull (idx:=idx), M, Function.comp_def, tri_at,
    Sum.elim_inl, Sum.elim_inr, plus, slice]

theorem eval_rMinus (l : List I) :
    (rMinus b idx t r l).eval d x = minus b (slice idx d (x t)) (x r) l := by
  simp only [rMinus, Open.eval_join, Open.eval_power, eval_bind_unit, eval_rChain (t:=t),
    eval_rPush (idx:=idx) (t:=t), eval_rN (t:=Sum.inl t), eval_single,
    B, Function.comp_def, pair_at, Sum.elim_inl, Sum.elim_inr, minus, slice]

theorem eval_rRoots :
    (rRoots b idx t r).eval d x = roots b (slice idx d (x t)) (x r) := by
  simp only [rRoots, eval_lead, Open.eval_join, Open.eval_power, Open.eval_each,
    eval_single, T, Function.comp_def, pair_at, eval_rPick (idx:=idx),
    eval_rPlus, eval_rMinus, roots]
  rw [show (slice idx d (x t)).T (x r) = d .T (pair (x t) (x r)) from rfl]
  rw [show b.copies = b.neg.length + 1 from rfl]
  simp only [pow_succ', mul_assoc]

theorem eval_rRight : (rRight b idx t).eval d x = right b (slice idx d (x t)) := by
  simp only [rRight, eval_bind_unit, eval_rRoots, Sum.elim_inl, Sum.elim_inr, right]

theorem eval_rSquare : (rSquare t).eval d x = ∑ v, d .factor (pair (x t) v) ^ 2 := by
  simp only [rSquare, eval_bind_unit, eval_lead, eval_single, factor, Function.comp_def,
    pair_at, Sum.elim_inl, Sum.elim_inr, pow_two]

def triples (D : Type) : (Fin 3 → D) ≃ D × D × D where
  toFun f := (f 0,f 1,f 2)
  invFun z := tri z.1 z.2.1 z.2.2
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

theorem close3 (o : Open ar (Fin 3)) :
    o.close.eval d = ∑ t, ∑ s, ∑ c, o.eval d (tri t s c) := by
  letI : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a = b)
  rw [Open.eval_close]
  let g := fun z : D × D × D => o.eval d (tri z.1 z.2.1 z.2.2)
  calc
    _ = ∑ z, g z := Fintype.sum_equiv (triples D) _ g (fun x =>
      congrArg (o.eval d) ((triples D).symm_apply_apply x).symm)
    _ = _ := by simp only [g, Fintype.sum_prod_type]

theorem eval_lhs [Fintype W] : (lhs b idx).eval d = q b idx d := by
  simp only [lhs, close3, eval_lead, lBranch, Open.eval_join, Open.eval_power, eval_single,
    eval_rDiag (idx:=idx), eval_rRow, mark, factor, Function.comp_def, tri_at, pair_at, q, left]
  simp only [mul_assoc]
  rfl

theorem eval_rhs : (rhs b idx).eval d = p b idx d := by
  simp only [rhs, close3, eval_lead, rBranch, Open.eval_join, Open.eval_power,
    eval_rDiag (idx:=idx), eval_rSquare, eval_rRight, mark, Function.comp_def, tri_at, p]
  simp only [mul_assoc]
  rfl

#print axioms eval_lhs
#print axioms eval_rhs
end
end Bag.Effective.Mesh.Grid
