import Bag.EffectiveOpPrint

namespace Bag.Effective.Flat
open Encodable
noncomputable section
variable {A B : Type} [Primcodable A] [Primcodable B]

theorem pr_map {f : A → B} (hf : Primrec f) : Primrec (List.map f) :=
  Primrec.list_map Primrec.id (hf.comp Primrec.snd).to₂

theorem pr_inLeft : Primrec inLeft := Primrec.encode.comp Primrec.sumInl
theorem pr_inRight : Primrec inRight := Primrec.encode.comp Primrec.sumInr
theorem pr_merge : Primrec₂ merge :=
  .mk <| Primrec.list_append.comp ((pr_map pr_inLeft).comp Primrec.fst)
    ((pr_map pr_inRight).comp Primrec.snd)

theorem pr_rename {f : A → B} (hf : Primrec f) : Primrec (recolor f) :=
  pr_map (Primrec.fst.pair ((pr_map hf).comp Primrec.snd))

theorem pr_sumMap {f : ℕ → ℕ} (hf : Primrec f) : Primrec (Sum.map (@id ℕ) f) := by
  refine (Primrec.sumCasesOn (Primrec.id (α:=Term)) (Primrec.sumInl.comp Primrec.snd).to₂
    (Primrec.sumInr.comp (hf.comp Primrec.snd)).to₂).of_eq ?_
  rintro (_|_) <;> rfl

theorem pr_join : Primrec₂ join :=
  .mk <| (pr_merge.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.list_append.comp
      ((pr_rename (pr_sumMap pr_inLeft)).comp (Primrec.snd.comp Primrec.fst))
      ((pr_rename (pr_sumMap pr_inRight)).comp (Primrec.snd.comp Primrec.snd)))

theorem pr_fold : Primrec (fun l : List Piece => l.foldr join blank) :=
  Primrec.list_foldr Primrec.id (Primrec.const blank)
    (pr_join.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

theorem pr_fresh : Primrec fresh :=
  Primrec.fst.pair ((pr_rename Primrec.sumInr).comp Primrec.snd)

theorem pr_fixed : Primrec fixed :=
  (Primrec.const []).pair ((pr_rename Primrec.sumInl).comp Primrec.snd)

theorem pr_close : Primrec₂ close :=
  .mk <| (pr_merge.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).pair
    ((Primrec.const []).pair
      ((pr_rename (Primrec.sumInl.comp Primrec.encode)).comp (Primrec.snd.comp Primrec.snd)))

#print axioms pr_join
#print axioms pr_close
end
end Bag.Effective.Flat
