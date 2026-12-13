import Bag.EffectiveJHom

namespace Bag.Effective.Flat
open Raw Corridor J
open scoped Classical
noncomputable section

def innerNames : Names Inside where
  seq := Finset.univ.toList
  nd := Finset.nodup_toList _
  all := fun _ => by simp
  tag i := i.val.val
  inj _ _ h := Subtype.ext (Fin.ext h)

def stencil := J.block.body.map (stamp bin (Sum.map Bool.toNat innerNames.tag))

def glue (t : Atom ℕ) (u : Term) : Term :=
  Sum.map (fun i => (t.2[i]?).getD 0) id u

def inkJ (t : Atom ℕ) : Piece :=
  (names innerNames, recolor (glue t) stencil)

def drawJ (c : Code) : Code :=
  close c.1 (((erase c).2.map inkJ).foldr join blank)

def mirror (w : Pair) : Pair := (0,drawJ w.2.1,drawJ w.2.2)

theorem inkJ_eq {A : Type} (x : Names A) (t : Arc A) :
    prints bin x (piece t) (inkJ (stamp bin x.tag t)) := by
  refine ⟨innerNames,?_⟩
  simp only [inkJ,recolor,piece,Gadget.wire,stencil,List.map_map,Function.comp_def,stamp,
    Raw.Atom.rename]
  congr 1


theorem drawJ_eq (q : CQ binary) (x : Names q.V) :
    ∃ v : Names (decorate q).V, drawJ (code bin q x) = code bin (decorate q) v := by
  rw [drawJ,erase_code]
  simp only [render,List.map_map]
  exact (prints.each piece _ q.body (inkJ_eq x)).close

theorem Real.mirror {q p : CQ binary} {w : Pair} (h : Real q p w) :
    Real (decorate q) (decorate p) (Flat.mirror w) := by
  obtain ⟨x,y,rfl⟩ := h
  obtain ⟨u,hu⟩ := drawJ_eq q x
  obtain ⟨v,hv⟩ := drawJ_eq p y
  exact ⟨u,v,by simp only [Flat.mirror,hu,hv]⟩

theorem pr_glue : Primrec₂ glue := by
  refine Primrec₂.mk ?_
  have row : Primrec (fun z : Atom ℕ × Term => z.1.2) := Primrec.snd.comp Primrec.fst
  refine (Primrec.sumCasesOn (Primrec.snd (α:=Atom ℕ) (β:=Term))
    (Primrec.sumInl.comp (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (row.comp Primrec.fst) Primrec.snd) (.const 0))).to₂
    (Primrec.sumInr.comp Primrec.snd).to₂).of_eq ?_
  rintro ⟨_,(_|_)⟩ <;> rfl

theorem pr_inkJ : Primrec inkJ :=
  (Primrec.const _).pair (Primrec.list_map (.const stencil)
    (((Primrec.fst.comp Primrec.snd).pair
      (Primrec.list_map (Primrec.snd.comp Primrec.snd)
        (pr_glue.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)).to₂))

theorem pr_drawJ : Primrec drawJ :=
  pr_close.comp Primrec.fst (pr_fold.comp ((pr_map pr_inkJ).comp (Primrec.snd.comp pr_erase)))

theorem pr_mirror : Primrec mirror :=
  (Primrec.const 0).pair ((pr_drawJ.comp (Primrec.fst.comp Primrec.snd)).pair
    (pr_drawJ.comp (Primrec.snd.comp Primrec.snd)))

#print axioms Real.mirror
#print axioms pr_mirror
end
end Bag.Effective.Flat
