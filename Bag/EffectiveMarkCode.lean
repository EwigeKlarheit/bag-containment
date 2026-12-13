import Bag.EffectiveMarkSchema
namespace Bag.Effective.Flat
open Raw
noncomputable section

def leftMark (d : Index) (q : Code) :=
  close [0,1] (join (join (join ribbon (auxTag d)) pins) (headTag (erase q)))
def rightMark (d : Index) (n : ℕ) (q : Code) :=
  close [0,1] (join (join (join (join ribbon (auxTag d)) squared)
    ((List.replicate n (auxTag d)).foldr join blank)) (headTag (erase q)))

def markPair (z : Syntax) : Pair :=
  (0,leftMark z.1 (flatten z).2.1,rightMark z.1 z.2.1.length (flatten z).2.2)

theorem markPair_eq (z : Syntax) :
    ∃ (x : Names (markLeft z).V) (y : Names (markRight z).V), markPair z =
      (0,code (markSchema z.1) (markLeft z) x,code (markSchema z.1) (markRight z) y) := by
  have l : prints (markSchema z.1) boolMark Marked.link ribbon := ⟨zero,rfl⟩
  have p : prints (markSchema z.1) boolMark Marked.unary pins := ⟨zero,rfl⟩
  have s : prints (markSchema z.1) boolMark Marked.square squared := ⟨unitMark,rfl⟩
  obtain ⟨x,y,w⟩ := flatten_eq z
  have a := l.join (aux_spec z.1)
  obtain ⟨u,h⟩ := ((a.join p).join (tag_spec z.1 _ x)).close
  obtain ⟨v,t⟩ :=
    (((a.join s).join (pow_spec (aux_spec z.1) z.2.1.length)).join (tag_spec z.1 _ y)).close
  refine ⟨u,v,?_⟩
  rw [markPair,w]
  dsimp only [leftMark,rightMark]
  rw [erase_code,erase_code]
  exact Prod.ext rfl (Prod.ext h t)

theorem pr_banner : Primrec banner :=
  (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)).pair
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
      (Primrec.list_cons.comp (Primrec.const (.inl 0 : Term))
        ((pr_map Primrec.sumInr).comp Primrec.snd)) ((pr_map Primrec.sumInr).comp Primrec.snd))

theorem pr_headTag : Primrec headTag :=
  Primrec.fst.pair ((pr_map pr_banner).comp Primrec.snd)

theorem pr_auxTag : Primrec auxTag :=
  pr_cells.pair (singleton.comp ((Primrec.const 2).pair
    (Primrec.list_cons.comp (Primrec.const (.inl 1 : Term)) ((pr_map Primrec.sumInr).comp pr_cells))))

theorem pr_markPair : Primrec markPair := by
  have a : Primrec fun z : Syntax => join ribbon (auxTag z.1) :=
    pr_join.comp (Primrec.const ribbon) (pr_auxTag.comp Primrec.fst)
  have c : Primrec fun z : Syntax => (List.replicate z.2.1.length (auxTag z.1)).foldr join blank :=
    pr_fold.comp (pr_copy (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
      (pr_auxTag.comp Primrec.fst))
  exact (Primrec.const 0).pair
    ((pr_close.comp (Primrec.const [0,1]) (pr_join.comp
      (pr_join.comp a (Primrec.const pins))
      (pr_headTag.comp (pr_erase.comp (Primrec.fst.comp (Primrec.snd.comp pr_flatten)))))).pair
    (pr_close.comp (Primrec.const [0,1]) (pr_join.comp
      (pr_join.comp (pr_join.comp a (Primrec.const squared)) c)
      (pr_headTag.comp (pr_erase.comp (Primrec.snd.comp (Primrec.snd.comp pr_flatten)))))))

#print axioms markPair_eq
#print axioms pr_markPair
end
end Bag.Effective.Flat
