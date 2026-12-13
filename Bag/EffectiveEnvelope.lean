import Bag.EffectivePanel
import Bag.EffectiveCompleteness

/- A finite bound on all port colours computable from the two rectangle
   dimensions alone. Enumerating every sublist is for effectivity only. -/
namespace Bag.Effective.Flat
open Encodable
noncomputable section

def choices (l : List ℕ) : List (List ℕ) :=
  l.foldr (fun i acc => acc ++ acc.map (List.cons i)) [[]]

theorem filtered {V : Type} (x : List V) (p : V → Bool) (f : V → ℕ) :
    (x.filter p).map f ∈ choices (x.map f) := by
  induction x with
  | nil => exact List.mem_cons_self
  | cons i x ih =>
    rw [List.map_cons, List.filter_cons]
    change _ ∈ choices (x.map f) ++ (choices (x.map f)).map (List.cons (f i))
    split
    · exact List.mem_append_right _ (List.mem_map_of_mem ih)
    · exact List.mem_append_left _ ih

def tableOf (d : Index) : Envelope :=
  (0,(cells d).length) ::
  (choices (cells d)).map (fun l => (encode l + 1,l.length))

theorem tableOf_spec (d : Index) : Covers (signature d) (tableOf d) := by
  rintro (_|S)
  · have eq : (grid d).seq.length = (cells d).length := by
      rw [← grid_names,names,List.length_map]
    change (0,(grid d).seq.length) ∈ _
    rw [eq]
    exact List.mem_cons_self
  · have mem : names (within d S) ∈ choices (cells d) := by
      rw [within,names_sub,← grid_names]
      exact filtered _ _ _
    refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,mem,?_⟩)
    exact Prod.ext rfl (List.length_map _)

theorem pr_choices : Primrec choices :=
  Primrec.list_foldr Primrec.id (Primrec.const [[]])
    (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_map (Primrec.snd.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          Primrec.snd).to₂)).to₂

theorem pr_tableOf : Primrec tableOf :=
  Primrec.list_cons.comp ((Primrec.const 0).pair (Primrec.list_length.comp pr_cells))
    ((pr_map ((Primrec.succ.comp Primrec.encode).pair Primrec.list_length)).comp
      (pr_choices.comp pr_cells))

def canvases (k : ℕ) (e : Envelope) (w : Pair) : Pair :=
  (0,panel k e w.2.1,panel k e w.2.2)

theorem pr_canvases (k : ℕ) : Primrec₂ (canvases k) :=
  .mk <| (Primrec.const 0).pair
    (((pr_panel k).comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
      ((pr_panel k).comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

def graph (k : ℕ) (z : Syntax) : Pair := canvases k (tableOf z.1) (flatten z)

theorem pr_graph (k : ℕ) : Primrec (graph k) :=
  (pr_canvases k).comp (pr_tableOf.comp Primrec.fst) pr_flatten

#print axioms tableOf_spec
#print axioms pr_graph
end
end Bag.Effective.Flat
