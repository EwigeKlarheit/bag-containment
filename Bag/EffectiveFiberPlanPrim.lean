import Bag.EffectiveFiberPlan
import Bag.EffectiveFilters

/- Eliminate the dependent column and role types from the enumeration by
   commuting the injective column labels through suffixes and dedup. -/
namespace Bag.Effective.Mesh.Grid
open Encodable
open scoped Classical
noncomputable section

private theorem dedup_map {Y Z : Type} [DecidableEq Y] [DecidableEq Z]
    {f : Y → Z} (hf : Function.Injective f) (l : List Y) :
    l.dedup.map f = (l.map f).dedup := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.dedup_cons,List.map_cons,List.dedup_cons]
    simp only [List.mem_map_of_injective hf]
    split <;> simp only [List.map_cons,ih]

def codedNodes (p n : List (List ℕ)) := ([] :: (p ++ n.flatMap List.tails)).dedup

private theorem node_map {Y : Type} [DecidableEq Y] {f : Y → ℕ} (hf : Function.Injective f)
    (p n : List (List Y)) :
    ([] :: (p ++ n.flatMap List.tails)).dedup.map (List.map f) =
      codedNodes (p.map (List.map f)) (n.map (List.map f)) := by
  rw [dedup_map hf.list_map]
  simp only [codedNodes,List.map_cons,List.map_nil,List.map_append,List.map_flatMap,
    List.flatMap_map,List.map_tails]

variable (d : Index) (w : Sides)

theorem grid_coords (v : Terms) :
    (v.map (List.map (Effective.read d))).map (List.map (Flat.grid d).tag) =
      v.map (Flat.coords d) := by
  simp only [List.map_map,Function.comp_def]
  rfl

theorem plan_names : Flat.names (plan d w).names =
    Flat.merge (Flat.cells d)
      ((codedNodes (w.1.map (Flat.coords d)) (w.2.map (Flat.coords d))).map encode) := by
  change Flat.names (Flat.plus (Flat.grid d) (roleNames d w)) = _
  rw [Flat.plus_names,Flat.grid_names]
  have eq : Flat.names (roleNames d w) =
      ((nodeLists d w).map (List.map (Flat.grid d).tag)).map encode := by
    rw [List.map_map]
    exact List.attach_map_val (l := nodeLists d w) (f := encode ∘ List.map (Flat.grid d).tag)
  rw [eq,nodeLists,node_map (Flat.grid d).inj,posLists,negLists,grid_coords,grid_coords]

theorem plan_input : input (plan d w) (Flat.grid d).tag =
    (Flat.names (plan d w).names, w.1.map (Flat.coords d), w.2.map (Flat.coords d)) :=
  Prod.ext rfl (Prod.ext (grid_coords d w.1) (grid_coords d w.2))

theorem pr_suffixes : Primrec (List.tails (α := ℕ)) := by
  have s : Primrec₂ (fun (_ : List ℕ) (a : ℕ × List ℕ × List (List ℕ)) =>
      (a.1 :: a.2.1) :: a.2.2) :=
    .mk <| Primrec.list_cons.comp (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  refine (Primrec.list_rec Primrec.id (Primrec.const [[]]) s).of_eq ?_
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (a :: l) :: _ = _
    rw [List.tails_cons]
    exact congrArg (List.cons (a :: l)) ih

theorem pr_uniqueNodes : Primrec (List.dedup (α := List ℕ)) := by
  have mem {U : Type} [Primcodable U] [DecidableEq U] :
      PrimrecRel (fun a : U => fun l : List U => a ∈ l) := by
    have h : PrimrecPred (fun t : U × List U => t.2.idxOf t.1 < t.2.length) :=
      Primrec.nat_lt.comp (Primrec.list_idxOf.comp Primrec.fst Primrec.snd)
        (Primrec.list_length.comp Primrec.snd)
    exact h.of_eq fun _ => List.idxOf_lt_length_iff
  have s : Primrec₂ (fun (_ : List (List ℕ)) (a : List ℕ × List (List ℕ) × List (List ℕ)) =>
      if a.1 ∈ a.2.1 then a.2.2 else a.1 :: a.2.2) :=
    .mk <| Primrec.ite (mem.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  refine (Primrec.list_rec Primrec.id (Primrec.const []) s).of_eq ?_
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (if a ∈ l then _ else a :: _) = _
    rw [List.dedup_cons]
    split
    · exact ih
    · exact congrArg (List.cons a) ih

theorem pr_codedNodes : Primrec₂ codedNodes :=
  .mk <| pr_uniqueNodes.comp (Primrec.list_cons.comp (Primrec.const [])
    (Primrec.list_append.comp Primrec.fst
      (Primrec.list_flatMap Primrec.snd (pr_suffixes.comp Primrec.snd).to₂)))

theorem pr_grid_coords : Primrec₂ (fun d (v : Terms) => v.map (Flat.coords d)) :=
  .mk <| Primrec.list_map Primrec.snd
    (Flat.pr_coords.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

theorem pr_plan_names : Primrec₂ (fun d w => Flat.names (plan d w).names) := by
  simp only [plan_names]
  exact .mk <| Flat.pr_merge.comp (Flat.pr_cells.comp Primrec.fst)
    ((Flat.pr_map Primrec.encode).comp (pr_codedNodes.comp
      (pr_grid_coords.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (pr_grid_coords.comp Primrec.fst (Primrec.snd.comp Primrec.snd))))

theorem pr_plan_input : Primrec₂ (fun d w => input (plan d w) (Flat.grid d).tag) := by
  simp only [plan_input]
  exact .mk <| (pr_plan_names.comp Primrec.fst Primrec.snd).pair
    ((pr_grid_coords.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).pair
      (pr_grid_coords.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))

#print axioms plan_names
#print axioms plan_input
#print axioms pr_suffixes
#print axioms pr_uniqueNodes
#print axioms pr_codedNodes
#print axioms pr_grid_coords
#print axioms pr_plan_names
#print axioms pr_plan_input
end
end Bag.Effective.Mesh.Grid
