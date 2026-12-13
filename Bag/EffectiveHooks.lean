import Bag.EffectiveSpikeModel
import Bag.EffectiveHub
import Bag.EffectiveWeights

/- Keep the unary marker as a single edge ending at one common argument.
   Every other atom is expanded by a full corridor star. One extra edge
   joins the shared hub to that same argument. -/
namespace Bag.Effective.Sel
open Raw Corridor
open scoped Classical
noncomputable section
variable {R D V : Type} {a : R → Type}

def marker : Atom (ar a) V → Option V
  | ⟨.inl true,f⟩ => some (f ())
  | _ => none

def strip (q : CQ (ar a)) : CQ (ar a) where
  V := q.V
  body := q.body.filter fun u => (marker u).isNone

def points (q : CQ (ar a)) := q.body.filterMap marker

def hooks (l : List V) : Open binary V where
  Y := Unit
  body := l.map (fun i => ⟨(),ends (.inl i) (.inr ())⟩)

def edge (d : Input binary D) (i j : D) := d () (ends i j)

theorem hooks_eval [Fintype D] (l : List V) (d : Input binary D) (x : V → D) :
    (hooks l).eval d x = ∑ j, (l.map (fun i => edge d (x i) j)).prod := by
  letI : DecidableEq Unit := fun x y => Classical.propDecidable (x = y)
  refine Fintype.sum_equiv (Equiv.funUnique Unit D) _ _ fun y => ?_
  simp only [hooks,Body.wt,List.map_map]
  congr 1; apply List.map_congr_left
  intro i _
  exact congrArg (d ()) (by funext b; cases b <;> rfl)

variable (m : Layout (Hub.ar (ar a))) (q : CQ (ar a))

def net := Open.each (fun u : Atom (Hub.ar (ar a)) (Unit ⊕ q.V) =>
  Gadget.wire (branch m u.sym) u.args) (Hub.star (strip q)).body

def tags : List (Unit ⊕ q.V) := .inl () :: (points q).map Sum.inr

def wired := ((net m q).join (hooks (tags q))).close

def replace (s : Input (ar a) D) (w : D → ℕ) : Input (ar a) D
  | .inl true => fun x => w (x ())
  | .inl false => s (.inl false)
  | .inr r => s (.inr r)

theorem isolate (s : Input (ar a) D) (w : D → ℕ) (x : q.V → D) :
    Body.wt (strip q).body s x * ((points q).map (w ∘ x)).prod =
      Body.wt q.body (replace s w) x := by
  suffices ∀ l : Body (ar a) q.V,
      Body.wt (l.filter (fun u => (marker u).isNone)) s x *
      ((l.filterMap marker).map (w ∘ x)).prod = Body.wt l (replace s w) x from this q.body
  intro l
  induction l with
  | nil => rfl
  | cons u l ih =>
    rcases u with ⟨(_|_)|_,f⟩ <;>
      simp only [Body.wt,marker,List.filter_cons,List.filterMap_cons,Option.isNone,
        Bool.false_eq_true, ↓reduceIte,List.map_cons,List.prod_cons,Function.comp_apply,replace] at * <;>
      (rw [← ih]; ac_rfl)

variable [Fintype D]

def sliceDB (d : Input binary D) (c j : D) : Input (ar a) D :=
  replace (Hub.slice (Gadget.read (branch m) d) c) (fun i => edge d i j)

theorem evaluate (d : Input binary D) :
    (wired m q).eval d = ∑ j, ∑ c, edge d c j * q.eval (sliceDB m d c j) := by
  letI : DecidableEq (Unit ⊕ q.V) := fun x y => Classical.propDecidable (x = y)
  let e : (Unit ⊕ q.V → D) ≃ D × (q.V → D) :=
    (Equiv.sumArrowEquivProdArrow Unit q.V D).trans
      (Equiv.prodCongr (Equiv.funUnique Unit D) (Equiv.refl _))
  rw [wired,Open.eval_close]
  simp only [Open.eval_join,hooks_eval,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [CQ.eval,Finset.mul_sum]
  let f := fun z : D × (q.V → D) =>
    edge d z.1 j * Body.wt q.body (sliceDB m d z.1 j) z.2
  refine Eq.trans ?_ (Fintype.sum_prod_type f)
  refine Fintype.sum_equiv e _ f fun y => ?_
  let c := y (.inl ())
  let x := y ∘ Sum.inr
  let s := Hub.slice (Gadget.read (branch m) d) c
  have a : (net m q).eval d y = Body.wt (strip q).body s x := by
    simp only [net,Open.eval_each,Gadget.eval_wire,Body.wt,Hub.star,Open.close,
      Hub.openAt,strip,List.map_map]
    congr 1
    apply List.map_congr_left
    intro u _
    apply congrArg ((branch m u.sym).eval d)
    funext i
    rcases i with ⟨⟩|_ <;> rfl
  rw [a,tags,List.map_cons,List.prod_cons,List.map_map]
  change _ = edge d c j * Body.wt q.body (replace s (fun i => edge d i j)) x
  rw [← isolate]
  exact mul_left_comm _ _ _

#print axioms evaluate
end
end Bag.Effective.Sel
