import Bag.EffectiveEngrave

namespace Bag.Effective.Flat
open Raw Corridor Gadget Encodable
noncomputable section
variable {A R : Type} [Primcodable A] {a : R → Type}
variable {h b : A → ℕ} {t : A → Atom ℕ}

theorem pr_fan (ph : Primrec h) (pb : Primrec b) (pt : Primrec t) :
    Primrec (fun z => fan (h z) (b z) (t z)) :=
  Primrec.list_map
    (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.snd.comp pt)))
    (pr_draw (ph.comp Primrec.fst) (pb.comp Primrec.fst)
      (Primrec.encode.comp
        ((Primrec.fst.comp (pt.comp Primrec.fst)).pair Primrec.snd))
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp
        (Primrec.snd.comp (pt.comp Primrec.fst)) Primrec.snd) (Primrec.const 0))).to₂

theorem pr_drawOne (ph : Primrec h) (pb : Primrec b) (pt : Primrec t) :
    Primrec (fun z => drawOne (h z) (b z) (t z)) :=
  pr_bury.comp (pr_fold.comp (pr_fan ph pb pt))

theorem pr_drawAll {q : A → Closed} (ph : Primrec h) (pb : Primrec b) (pq : Primrec q) :
    Primrec (fun z => drawAll (h z) (b z) (q z)) :=
  pr_close.comp (Primrec.fst.comp pq)
    (pr_fold.comp (Primrec.list_map (Primrec.snd.comp pq)
      (pr_drawOne (ph.comp Primrec.fst) (pb.comp Primrec.fst) Primrec.snd).to₂))

def unbox (u : Term) := Sum.elim id id u

def erase (c : Code) : Closed := (c.1,recolor unbox c.2.2)

def raiseAtom (u : Atom ℕ) : Atom ℕ :=
  (u.1,inLeft 0 :: u.2.map inRight)

def raiseCode (u : Closed) : Closed :=
  (merge [0] u.1,u.2.map raiseAtom)

theorem erase_code (s : Schema a) (q : CQ a) (v : Names q.V) :
    erase (code s q v) = render s q v := by
  simp only [erase,code,render,recolor,List.map_map]
  congr 1
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_apply,stamp,List.map_map]
  rfl

theorem raise_eq (s : Schema a) (q : CQ a) (v : Names q.V) :
    raiseCode (render s q v) = render (cap s) (Hub.star q) (plus unitMark v) := by
  refine Prod.ext (plus_names unitMark v).symm ?_
  simp only [raiseCode,render,Hub.star,Open.close,Hub.openAt,List.map_map]
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_apply,stamp,cap,Hub.tag,List.map_cons,List.map_map,raiseAtom]
  rfl

theorem pr_erase : Primrec erase := by
  have p : Primrec unbox := by
    refine (Primrec.sumCasesOn (Primrec.id (α:=Term)) Primrec.snd.to₂ Primrec.snd.to₂).of_eq ?_
    rintro (_|_) <;> rfl
  exact Primrec.fst.pair ((pr_rename p).comp (Primrec.snd.comp Primrec.snd))

theorem pr_raise : Primrec raiseCode :=
  (pr_merge.comp (Primrec.const [0]) Primrec.fst).pair
    ((pr_map (Primrec.fst.pair (Primrec.list_cons.comp (Primrec.const (inLeft 0))
      ((pr_map pr_inRight).comp Primrec.snd)))).comp Primrec.snd)

theorem pr_augment : Primrec augment :=
  pr_map (Primrec.fst.pair (Primrec.succ.comp Primrec.snd))

def panel (k : ℕ) (e : Envelope) (q : Code) :=
  drawAll k (capacity (augment e)) (raiseCode (erase q))

theorem pr_panel (k : ℕ) : Primrec₂ (panel k) :=
  .mk <| pr_drawAll (Primrec.const k) (pr_capacity.comp (pr_augment.comp Primrec.fst))
    (pr_raise.comp (pr_erase.comp Primrec.snd))

def picture (s : Schema a) (e : Envelope) (he : Covers s e) (k : ℕ) (q : CQ a) :=
  expand (branch (layout (cap s) (augment e) (cap_covers s e he)
    (fun _ => ⟨.inl ()⟩) k)) (Hub.star q)

theorem panel_eq (s : Schema a) (e : Envelope) (he : Covers s e)
    (k : ℕ) (q : CQ a) (v : Names q.V) :
    ∃ y : Names (picture s e he k q).V,
      panel k e (code s q v) = code bin (picture s e he k q) y := by
  rw [panel,erase_code,raise_eq]
  exact drawAll_spec _ _ _ _ _ _ _

theorem picture_transfer [Fintype R] [∀ r, Fintype (a r)]
    (s : Schema a) (e : Envelope) (he : Covers s e)
    (k : ℕ) (q p : CQ a) (hq : q.Safe) (hp : p.Safe)
    (eq : q.body ≠ []) (ep : p.body ≠ []) (pos : q.Positive) :
    ((picture s e he k q).Bag (picture s e he k p) ↔ q.Bag p) ∧
    ((picture s e he k q).SetInput (picture s e he k p) ↔ q.Bag p) := by
  have z := binary_transfer (layout (cap s) (augment e) (cap_covers s e he)
    (fun _ => ⟨.inl ()⟩) k) _ _ (Hub.safe q hq eq) (Hub.safe p hp ep)
  exact ⟨z.1.trans (Hub.transfer q p eq ep pos),z.2.trans (Hub.transfer q p eq ep pos)⟩

#print axioms pr_panel
#print axioms panel_eq
#print axioms picture_transfer
end
end Bag.Effective.Flat
