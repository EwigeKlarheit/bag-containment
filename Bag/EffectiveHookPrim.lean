import Bag.EffectiveHookDraw

namespace Bag.Effective.Flat
noncomputable section

theorem pr_selTable : Primrec selTable :=
  Primrec.list_cons.comp (Primrec.const (0,2)) (Primrec.list_cons.comp (Primrec.const (1,1))
    (pr_map ((Primrec.nat_add.comp Primrec.fst (Primrec.const 2)).pair
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 2)))))

theorem pr_tab (i j : ℕ) : Primrec (tab i j) :=
  (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)).pair
    (Primrec.list_cons.comp (Primrec.const (.inl i : Term))
      (Primrec.list_cons.comp (Primrec.const (.inl j : Term)) ((pr_map Primrec.sumInr).comp Primrec.snd)))

theorem pr_sample (i j : ℕ) : Primrec (sample i j) :=
  Primrec.fst.pair ((pr_map (pr_tab i j)).comp Primrec.snd)

theorem pr_frontEnd : Primrec₂ frontEnd :=
  .mk <| pr_join.comp (pr_join.comp (Primrec.const start) ((pr_sample 1 1).comp Primrec.snd))
    ((pr_sample 0 0).comp Primrec.fst)

theorem pr_sendLeft : Primrec₂ sendLeft :=
  .mk <| pr_close.comp (Primrec.const [0,1]) (pr_join.comp
    (pr_join.comp (pr_frontEnd.comp Primrec.fst Primrec.snd) (Primrec.const (pinsAt 0)))
    ((pr_sample 0 1).comp Primrec.fst))

theorem pr_sendRight : Primrec₂ sendRight :=
  .mk <| pr_close.comp (Primrec.const [0,1,2]) (pr_join.comp
    (pr_join.comp
      (pr_join.comp (pr_frontEnd.comp Primrec.fst Primrec.snd) (Primrec.const (pinsAt 2)))
      ((pr_sample 2 1).comp Primrec.snd)) (pr_fold.comp
        (pr_copy (Primrec.const 2) ((pr_sample 0 2).comp Primrec.fst))))

theorem pr_selPair : Primrec selPair := by
  have x : Primrec (fun w : Pair => erase w.2.1) := pr_erase.comp (Primrec.fst.comp Primrec.snd)
  have y : Primrec (fun w : Pair => erase w.2.2) := pr_erase.comp (Primrec.snd.comp Primrec.snd)
  exact (Primrec.const 0).pair ((pr_sendLeft.comp x y).pair (pr_sendRight.comp x y))

theorem pr_filter' {A : Type} [Primcodable A] {p : A → Bool} (hp : Primrec p) :
    Primrec (fun l : List A => l.filter p) := by
  simp only [List.filter_eq_foldr]
  exact Primrec.list_foldr Primrec.id (Primrec.const [])
    (Primrec.cond (hp.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

theorem pr_clean : Primrec clean :=
  Primrec.fst.pair ((pr_filter' (Primrec.not.comp
    (Primrec.beq.comp Primrec.fst (Primrec.const 1)))).comp Primrec.snd)

theorem pr_taps : Primrec taps := by
  have f : Primrec (fun t : Atom ℕ => inRight (t.2.headD 0)) := by
    simp only [List.headD_eq_head?_getD]
    exact pr_inRight.comp (Primrec.option_getD.comp (Primrec.list_head?.comp Primrec.snd)
      (Primrec.const 0))
  exact Primrec.list_cons.comp (Primrec.const (inLeft 0))
    ((pr_map f).comp ((pr_filter' (Primrec.beq.comp Primrec.fst (Primrec.const 1))).comp Primrec.snd))

theorem pr_arrows : Primrec arrows :=
  (Primrec.const [0]).pair (pr_map ((Primrec.const 0).pair
    (Primrec.list_cons.comp Primrec.sumInl (Primrec.const [(.inr 0 : Term)]))))

theorem pr_wpanel : Primrec₂ wpanel := by
  have b : Primrec fun z : Envelope × Code => capacity (augment (selTable z.1)) :=
    pr_capacity.comp (pr_augment.comp (pr_selTable.comp Primrec.fst))
  have u : Primrec fun z : Envelope × Code => raiseCode (clean (erase z.2)) :=
    pr_raise.comp (pr_clean.comp (pr_erase.comp Primrec.snd))
  exact .mk <| pr_close.comp (Primrec.fst.comp u) (pr_join.comp
    (pr_fold.comp (Primrec.list_map (Primrec.snd.comp u)
      (pr_drawOne (Primrec.const 1) (b.comp Primrec.fst) Primrec.snd).to₂))
    (pr_arrows.comp (pr_taps.comp (pr_erase.comp Primrec.snd))))

def iron (z : Syntax) : Pair :=
  let q := selPair (markPair z)
  (0,wpanel (markTable z.1) q.2.1,wpanel (markTable z.1) q.2.2)

theorem pr_iron : Primrec iron := by
  have q := pr_selPair.comp pr_markPair
  have t : Primrec fun z : Syntax => markTable z.1 := pr_markTable.comp Primrec.fst
  exact (Primrec.const 0).pair ((pr_wpanel.comp t (Primrec.fst.comp (Primrec.snd.comp q))).pair
    (pr_wpanel.comp t (Primrec.snd.comp (Primrec.snd.comp q))))

#print axioms pr_iron
end
end Bag.Effective.Flat
