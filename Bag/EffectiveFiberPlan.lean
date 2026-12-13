import Bag.EffectiveColumns
import Bag.EffectiveMeshSpace
import Bag.EffectiveGridRegular
import Bag.EffectiveGridPrint
import Bag.EffectiveScore

/- Explicit role enumeration. Only positive scopes, suffixes of negative
   scopes, and the empty scope require nodes. Clause *occurrences* remain
   untouched: deduplication is confined to the list of variable names. -/
namespace Bag.Effective.Mesh.Grid
open Encodable
open scoped Classical
noncomputable section

variable (d : Index) (w : Sides)

def posLists := w.1.map (List.map (Effective.read d))
def negLists := w.2.map (List.map (Effective.read d))
def nodeLists := ([] :: (posLists d w ++ (negLists d w).flatMap List.tails)).dedup

abbrev Roles := {l : List (Col d) // l ∈ nodeLists d w}
abbrev W := Col d ⊕ Roles d w

theorem node_mem (l : List (Col d)) :
    l ∈ nodeLists d w ↔ l = [] ∨ l ∈ posLists d w ∨ (∃ z ∈ negLists d w, l <:+ z) := by
  simp only [nodeLists,List.mem_dedup,List.mem_cons,List.mem_append,List.mem_flatMap,List.mem_tails]

def roleNames : Flat.Names (Roles d w) where
  seq := (nodeLists d w).attach
  nd := List.nodup_attach.mpr (List.nodup_dedup _)
  all := List.mem_attach _
  tag v := encode (v.val.map (Flat.grid d).tag)
  inj := fun _ _ e => Subtype.ext ((Flat.grid d).inj.list_map (encode_injective e))

def selectRole (l : List (Col d)) : Roles d w :=
  if h : l ∈ nodeLists d w then ⟨l,h⟩ else ⟨[],(node_mem d w []).mpr (.inl rfl)⟩

def plan : Plan (Col d) (W d w) where
  pos := posLists d w
  neg := negLists d w
  atom := Sum.inl
  node l := .inr (selectRole d w l)
  names := Flat.plus (Flat.grid d) (roleNames d w)

def view : W d w → Finset (Col d)
  | .inl i => {i}
  | .inr l => l.val.toFinset

theorem select_val (l : List (Col d)) (h : l ∈ nodeLists d w) : (selectRole d w l).val = l :=
  by rw [selectRole,dif_pos h]

theorem plan_node (l : List (Col d)) (h : l ∈ nodeLists d w) :
    (plan d w).node l = .inr ⟨l,h⟩ := congrArg Sum.inr (Subtype.ext (select_val d w l h))

theorem plan_tags : Tags (plan d w) (Flat.grid d).tag := by
  refine ⟨fun _ => rfl,fun l h => ?_⟩
  rw [plan_node d w l ((node_mem d w l).mpr h)]
  rfl

theorem plan_views : Views (plan d w) (view d w) := by
  refine ⟨fun _ => rfl,?_,?_,?_⟩
  · rw [plan_node d w [] ((node_mem d w []).mpr (.inl rfl))]
    rfl
  · intro l m
    rw [plan_node d w l ((node_mem d w l).mpr (.inr (.inl m)))]
    ext i; simp only [view,List.mem_toFinset]
  · intro l m z hz
    rw [plan_node d w z ((node_mem d w z).mpr (.inr (.inr ⟨l,m,hz⟩)))]
    ext i; simp only [view,List.mem_toFinset]

theorem plan_proper : Proper (plan d w) := by
  refine ⟨fun _ _ => by nofun,?_⟩
  intro l m i s hs e
  have h := (List.suffix_cons i s).trans hs
  rw [plan_node d w s ((node_mem d w s).mpr (.inr (.inr ⟨l,m,h⟩))),
      plan_node d w (i::s) ((node_mem d w _).mpr (.inr (.inr ⟨l,m,hs⟩)))] at e
  have bad : s = i :: s := congrArg Subtype.val (Sum.inr.inj e)
  simpa using congrArg List.length bad

theorem plan_cover (u : W d w) :
    (∃ i, (plan d w).atom i = u) ∨
    (∃ l ∈ (plan d w).pos, (plan d w).node l = u) ∨
    (∃ l ∈ (plan d w).neg, ∃ s, s <:+ l ∧ (plan d w).node s = u) ∨
    (plan d w).node [] = u := by
  rcases u with i | ⟨l,h⟩
  · exact .inl ⟨i,rfl⟩
  have e := plan_node d w l h
  rcases (node_mem d w l).mp h with rfl|m|⟨z,m,hz⟩
  · exact .inr (.inr (.inr e))
  · exact .inr (.inl ⟨l,m,e⟩)
  · exact .inr (.inr (.inl ⟨z,m,l,hz,e⟩))

theorem plan_form : (plan d w).form = decode d w := by
  simp only [Plan.form,plan,posLists,negLists,decode,List.map_map,Function.comp_def]
  congr 1 <;> apply List.map_congr_left <;> intro l _ <;> ext i <;>
    simp only [Effective.support,List.mem_toFinset]

#print axioms plan_tags
#print axioms plan_views
#print axioms plan_proper
#print axioms plan_cover
#print axioms plan_form
end
end Bag.Effective.Mesh.Grid
