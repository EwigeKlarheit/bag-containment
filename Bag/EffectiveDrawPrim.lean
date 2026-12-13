import Bag.EffectiveDraw

namespace Bag.Effective.Flat
open Raw.Corridor
noncomputable section
variable {A : Type} [Primcodable A] {h b j u i n : A → ℕ}

theorem pr_len : Primrec₂ len :=
  .mk <| Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 4) Primrec.fst))
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)

theorem pr_tone (ph : Primrec h) (pb : Primrec b) (pj : Primrec j) (pi : Primrec i) :
    Primrec (fun z => tone (h z) (b z) (j z) (i z)) :=
  Primrec.ite (Primrec.eq.comp pi (Primrec.const 0)) (Primrec.const 0) <|
  Primrec.ite (Primrec.nat_le.comp
    (Primrec.nat_add.comp (pr_len.comp ph pb) (Primrec.const 2)) pi) (Primrec.const 4) <|
  Primrec.ite (Primrec.nat_le.comp pi
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp ph pj))
      (Primrec.const 2)))
    (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mod.comp (Primrec.succ.comp pi) (Primrec.const 2)))
    (Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mod.comp pi (Primrec.const 2)))

theorem pr_loc (pn : Primrec n) (pu : Primrec u) (pi : Primrec i) :
    Primrec (fun z => loc (n z) (u z) (i z)) :=
  Primrec.ite (Primrec.eq.comp pi (Primrec.const 0)) (Primrec.sumInl.comp (Primrec.succ.comp pu))
    (Primrec.ite (Primrec.nat_lt.comp pi (Primrec.nat_add.comp pn (Primrec.const 2)))
      (Primrec.sumInr.comp (Primrec.nat_sub.comp pi (Primrec.const 1))) (Primrec.const (.inl 0 : Term)))

theorem pr_stroke (ph : Primrec h) (pb : Primrec b) (pj : Primrec j) (pu : Primrec u)
    (pi : Primrec i) : Primrec (fun z => stroke (h z) (b z) (j z) (u z) (i z)) := by
  have a := pr_loc (pr_len.comp ph pb) pu pi
  have c := pr_loc (pr_len.comp ph pb) pu (Primrec.succ.comp pi)
  exact (Primrec.const 0).pair <|
    Primrec.ite (Primrec.nat_lt.comp (pr_tone ph pb pj pi) (pr_tone ph pb pj (Primrec.succ.comp pi)))
      (Primrec.list_cons.comp a (Primrec.list_cons.comp c (Primrec.const [])))
      (Primrec.list_cons.comp c (Primrec.list_cons.comp a (Primrec.const [])))

theorem pr_draw (ph : Primrec h) (pb : Primrec b) (pj : Primrec j) (pu : Primrec u) :
    Primrec (fun z => draw (h z) (b z) (j z) (u z)) :=
  (Primrec.list_range.comp (Primrec.succ.comp (pr_len.comp ph pb))).pair
    (Primrec.list_map (Primrec.list_range.comp
      (Primrec.nat_add.comp (pr_len.comp ph pb) (Primrec.const 2)))
      (pr_stroke (ph.comp Primrec.fst) (pb.comp Primrec.fst)
        (pj.comp Primrec.fst) (pu.comp Primrec.fst) Primrec.snd).to₂)

theorem pr_hide : Primrec hide := by
  have l : Primrec (fun i : ℕ => hide (.inl i)) := by
    refine (Primrec.nat_casesOn Primrec.id (Primrec.const (.inr (inLeft 0) : Term))
      (Primrec.sumInl.comp Primrec.snd).to₂).of_eq ?_
    rintro (_|_) <;> rfl
  refine (Primrec.sumCasesOn (Primrec.id (α:=Term)) (l.comp Primrec.snd).to₂
    (Primrec.sumInr.comp (pr_inRight.comp Primrec.snd)).to₂).of_eq ?_
  rintro (_|_) <;> rfl

theorem pr_bury : Primrec bury :=
  (pr_merge.comp (Primrec.const [0]) Primrec.fst).pair ((pr_rename pr_hide).comp Primrec.snd)

#print axioms pr_draw
#print axioms pr_bury
end
end Bag.Effective.Flat
