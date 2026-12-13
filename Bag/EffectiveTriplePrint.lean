import Bag.EffectiveTripleBase
import Bag.EffectivePanel

/- Fixed finite substitution tables give primitive recursive reductions
   on flat query pairs, without any choice of names at runtime. Each
   atom occurrence gets a disjoint copy by the existing join printer. -/
namespace Bag.Effective.Flat
open Raw Gadget
open scoped Classical
noncomputable section

def ter : Schema Triple.ternary where
  sym := fun _ => 0
  inj := fun _ _ _ => rfl
  pos := fun _ => (seqn 3).toListing

namespace Stencils
variable {V R S : Type} {a : R → Type} {b : S → Type}

def localNames (V : Type) [Fintype V] : Names V where
  seq := Finset.univ.toList
  nd := Finset.nodup_toList _
  all := by simp
  tag v := (Fintype.equivFin V v).val
  inj := Fin.val_injective.comp (Fintype.equivFin V).injective

def place (t : Atom ℕ) (u : Term) : Term := Sum.map (fun i => t.2[i]?.getD 0) id u

theorem pr_place : Primrec₂ place := by
  refine Primrec₂.mk ?_
  have row : Primrec (fun z : Atom ℕ × Term => z.1.2) := Primrec.snd.comp Primrec.fst
  refine (Primrec.sumCasesOn (Primrec.snd (α:=Atom ℕ) (β:=Term))
    (Primrec.sumInl.comp (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (row.comp Primrec.fst) Primrec.snd) (.const 0))).to₂
    (Primrec.sumInr.comp Primrec.snd).to₂).of_eq ?_
  rintro ⟨_,(_|_)⟩ <;> rfl

variable (G : Family a b) (s : Schema a) (t : Schema b)

def pattern (r : R) : Piece :=
  let y := localNames (G r).Y
  (names y,(G r).body.map (stamp t (Sum.map (fun i => (s.pos r).seq.idxOf i) y.tag)))

def lookup : List R → ℕ → Piece
  | [], _ => blank
  | r::l, j => if s.sym r = j then pattern G s t r else lookup l j

theorem lookup_eq {l : List R} (r : R) (h : r ∈ l) :
    lookup G s t l (s.sym r) = pattern G s t r := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rw [lookup]
    split
    next e => rw [s.inj e]
    next e => exact ih ((List.mem_cons.mp h).resolve_left (fun a => e (congrArg s.sym a.symm)))

theorem pr_lookup (l : List R) : Primrec (lookup G s t l) := by
  induction l with
  | nil => exact Primrec.const _
  | cons r l ih =>
    exact Primrec.ite (Primrec.eq.comp (Primrec.const (s.sym r)) Primrec.id)
      (Primrec.const _) ih

variable [Fintype R]

def ink (u : Atom ℕ) : Piece :=
  let q := lookup G s t Finset.univ.toList u.1
  (q.1,recolor (place u) q.2)

theorem pr_ink : Primrec (ink G s t) := by
  have h : Primrec (fun u : Atom ℕ => lookup G s t Finset.univ.toList u.1) :=
    (pr_lookup G s t _).comp Primrec.fst
  exact (Primrec.fst.comp h).pair (Primrec.list_map (Primrec.snd.comp h)
    (((Primrec.fst.comp Primrec.snd).pair
      (Primrec.list_map (Primrec.snd.comp Primrec.snd)
        (pr_place.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)).to₂))

theorem ink_eq (x : Names V) (u : Raw.Atom a V) :
    prints t x (Gadget.wire (G u.sym) u.args) (ink G s t (stamp s x.tag u)) := by
  refine ⟨localNames (G u.sym).Y,?_⟩
  simp only [ink,stamp,lookup_eq G s t u.sym (by simp : u.sym ∈ Finset.univ.toList),
    pattern,recolor,Gadget.wire,List.map_map,Function.comp_def,Raw.Atom.rename]
  congr 1
  apply List.map_congr_left
  intro v _
  congr 1
  apply List.map_congr_left
  intro i _
  cases e : v.args i with
  | inr => rfl
  | inl j =>
    simp [place,List.getElem?_map,List.getElem?_idxOf ((s.pos u.sym).all j)]

def draw (w : Code) : Code :=
  close w.1 (((erase w).2.map (ink G s t)).foldr join blank)

theorem pr_draw : Primrec (draw G s t) :=
  pr_close.comp Primrec.fst (pr_fold.comp ((pr_map (pr_ink G s t)).comp
    (Primrec.snd.comp pr_erase)))

theorem draw_eq (q : CQ a) (x : Names q.V) :
    ∃ v : Names (expand G q).V, draw G s t (code s q x) = code t (expand G q) v := by
  rw [draw,erase_code]
  simp only [render,List.map_map]
  exact (prints.each _ _ q.body (ink_eq G s t x)).close

end Stencils

variable {R : Type} {a : R → Type} [Fintype R] (m : Triple.Layout a) (s : Schema a)

def triple (w : Pair) : Pair :=
  (0,Stencils.draw (Triple.branch m) s ter w.2.1,Stencils.draw (Triple.branch m) s ter w.2.2)

theorem pr_triple : Primrec (triple m s) :=
  (Primrec.const 0).pair (((Stencils.pr_draw _ _ _).comp (Primrec.fst.comp Primrec.snd)).pair
    ((Stencils.pr_draw _ _ _).comp (Primrec.snd.comp Primrec.snd)))

theorem triple_correct (q p : CQ a) (x : Names q.V) (y : Names p.V) {w : Pair}
    (h : w = (0,code s q x,code s p y)) :
    ∃ (x' : Names (expand (Triple.branch m) q).V) (y' : Names (expand (Triple.branch m) p).V),
      triple m s w =
        (0,code ter (expand (Triple.branch m) q) x',code ter (expand (Triple.branch m) p) y') := by
  obtain ⟨u,e⟩ := Stencils.draw_eq (Triple.branch m) s ter q x
  obtain ⟨v,f⟩ := Stencils.draw_eq (Triple.branch m) s ter p y
  exact ⟨u,v,by simp only [triple,h,e,f]⟩

#print axioms Stencils.draw_eq
#print axioms triple_correct
#print axioms pr_triple
end
end Bag.Effective.Flat
