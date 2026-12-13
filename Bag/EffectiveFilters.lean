import Bag.EffectiveColumns

namespace Bag.Effective.Flat
noncomputable section

theorem pr_filter {A : Type} [Primcodable A] {f : A → List ℕ} {p : A → ℕ → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) : Primrec (fun x => (f x).filter (p x)) := by
  simp only [List.filter_eq_foldr]
  exact Primrec.list_foldr hf (Primrec.const [])
    (Primrec.cond (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

theorem pr_mem : PrimrecRel (fun i : ℕ => fun l : List ℕ => i ∈ l) := by
  have h : PrimrecPred (fun x : ℕ × List ℕ => x.2.idxOf x.1 < x.2.length) :=
    Primrec.nat_lt.comp (Primrec.list_idxOf.comp Primrec.fst Primrec.snd)
      (Primrec.list_length.comp Primrec.snd)
  exact h.of_eq fun x => List.idxOf_lt_length_iff

theorem pr_cells : Primrec cells := by
  refine Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst)) ?_
  refine .mk (Primrec.list_map
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))) ?_)
  exact .mk (Primrec.encode.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))

theorem pr_coords : Primrec₂ coords := by
  refine .mk (Primrec.list_map Primrec.snd ?_)
  exact .mk <| Primrec.encode.comp
    ((Primrec.nat_min.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
     (Primrec.nat_min.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))

theorem pr_chosen : Primrec₂ chosen := by
  refine .mk (pr_filter (pr_cells.comp Primrec.fst) ?_)
  exact .mk <| (pr_mem.comp Primrec.snd
    (pr_coords.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))).decide

theorem pr_rest : Primrec₂ rest := by
  refine .mk (pr_filter (pr_cells.comp Primrec.fst) ?_)
  exact .mk <| (pr_mem.comp Primrec.snd
    (pr_coords.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))).not.decide

#print axioms pr_chosen
#print axioms pr_rest
end
end Bag.Effective.Flat
