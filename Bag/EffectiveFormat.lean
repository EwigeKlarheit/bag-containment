import Bag.EffectiveEmitFlat
import Bag.EffectiveFilters

namespace Bag.Effective.Flat
noncomputable section

theorem pr_leaf : Primrec₂ leaf :=
  .mk <| (Primrec.succ.comp (Primrec.encode.comp (pr_chosen.comp Primrec.fst Primrec.snd))).pair
    (pr_chosen.comp Primrec.fst Primrec.snd)

theorem pr_symbol : Primrec₂ symbol :=
  .mk <| Primrec.option_casesOn Primrec.snd ((Primrec.const 0).pair (pr_cells.comp Primrec.fst))
    (pr_leaf.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

theorem pr_block : Primrec₂ block :=
  .mk <| (pr_cells.comp Primrec.fst).pair (Primrec.list_map Primrec.snd
    (pr_symbol.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)

theorem singleton {A : Type} [Primcodable A] : Primrec (fun a : A => [a]) :=
  Primrec.list_cons.comp Primrec.id (Primrec.const [])

theorem pr_arm : Primrec₂ arm := by
  refine .mk <| (pr_rest.comp Primrec.fst Primrec.snd).pair <|
    singleton.comp <| (Primrec.const 0).pair <| Primrec.list_map (pr_cells.comp Primrec.fst) ?_
  exact .mk <| Primrec.ite (pr_mem.comp Primrec.snd
    (pr_coords.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)))
    (Primrec.sumInl.comp Primrec.snd) (Primrec.sumInr.comp Primrec.snd)

theorem pr_prize : Primrec₂ prize :=
  .mk <| pr_fresh.comp ((pr_chosen.comp Primrec.fst Primrec.snd).pair
    (singleton.comp (pr_leaf.comp Primrec.fst Primrec.snd)))

theorem pr_left : Primrec₂ leftCode :=
  .mk <| pr_close.comp (Primrec.const [])
    (pr_fold.comp (Primrec.list_map Primrec.snd
      (pr_fresh.comp (pr_block.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂))

theorem pr_right : Primrec
    (fun z : Index × Rows × Terms × Terms => rightCode z.1 z.2.1 z.2.2.1 z.2.2.2) :=
  pr_close.comp (pr_cells.comp Primrec.fst) (pr_join.comp
    (pr_join.comp
      (pr_fold.comp (Primrec.list_map (Primrec.fst.comp Primrec.snd)
        (pr_fixed.comp (pr_block.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂))
      (pr_fold.comp (Primrec.list_map (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (pr_arm.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)))
    (pr_fold.comp (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (pr_prize.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)))

theorem pr_flatten : Primrec flatten :=
  (Primrec.const 0).pair
    ((pr_left.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).pair
      (pr_right.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))))

#print axioms pr_flatten
end
end Bag.Effective.Flat
