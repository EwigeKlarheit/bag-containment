import Bag.EffectiveOpPrim
import Bag.EffectiveSyntax

namespace Bag.Effective.Flat
open Encodable Raw
noncomputable section
variable {V : Type}

def sub (x : Names V) (p : V → Prop) [DecidablePred p] : Names {i // p i} where
  seq := (x.seq.filter (fun i => decide (p i))).attachWith p
    (fun i h => of_decide_eq_true (List.mem_filter.mp h).2)
  nd := by
    apply List.Nodup.of_map Subtype.val
    rw [show Subtype.val = (fun i : {i // p i} => id i.val) by rfl,
      List.attachWith_map_val,List.map_id_fun]
    exact x.nd.filter _
  all := by
    intro v
    rw [List.mem_attachWith,List.mem_filter]
    exact ⟨x.all _,decide_eq_true v.property⟩
  tag := x.tag ∘ Subtype.val
  inj := x.inj.comp Subtype.val_injective

theorem names_sub (x : Names V) (p : V → Prop) [DecidablePred p] :
    names (sub x p) = (x.seq.filter (fun i => decide (p i))).map x.tag := by
  unfold names sub
  exact List.attachWith_map_val _

theorem names_mem (x : Names V) (p : V → Prop) [DecidablePred p] (v : V) :
    x.tag v ∈ names (sub x p) ↔ p v := by
  rw [names_sub,List.mem_map]
  constructor
  · rintro ⟨u,h,e⟩
    rw [← x.inj e]
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · exact fun h => ⟨v,List.mem_filter.mpr ⟨x.all _,decide_eq_true h⟩,rfl⟩

variable (d : Index)

def raw (i : Col d) : Index := (i.1.val,i.2.val)

theorem raw_inj : Function.Injective (raw d) := by
  intro i j h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

def grid : Names (Col d) where
  seq := List.product (List.finRange (d.1+1)) (List.finRange (d.2+1))
  nd := (List.nodup_finRange _).product (List.nodup_finRange _)
  all := fun _ => List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩
  tag := encode ∘ raw d
  inj := encode_injective.comp (raw_inj d)

def cells : List ℕ :=
  (List.range (d.1+1)).flatMap fun i => (List.range (d.2+1)).map fun j => encode (i,j)

theorem grid_names : names (grid d) = cells d := by
  have r (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  unfold names cells
  rw [r,r,List.flatMap_map]
  change List.map _ (List.flatMap _ _) = _
  rw [List.map_flatMap]
  simp only [List.map_map]
  rfl

def within (s : Finset (Col d)) := sub (grid d) (fun i => i ∈ s)
def outside (s : Finset (Col d)) := sub (grid d) (fun i => i ∉ s)

def sym : Raw.R (Col d) → ℕ
  | none => 0
  | some s => encode (names (within d s)) + 1

def signature : Schema (Raw.ar (I:=Col d)) where
  sym := sym d
  inj := by
    rintro (_|s) (_|t) h
    · rfl
    · simp [sym] at h
    · simp [sym] at h
    · have e := (encode_injective (Nat.succ.inj h) :
        names (within d s) = names (within d t))
      congr 1
      ext i
      exact (names_mem (grid d) (fun j => j ∈ s) i).symm.trans
        ((congrArg (fun l => (grid d).tag i ∈ l) e).to_iff.trans
          (names_mem (grid d) (fun j => j ∈ t) i))
  pos
    | none => (grid d).toListing
    | some s => (within d s).toListing

def coords (l : Support) := l.map fun j => encode (min j.1 d.1,min j.2 d.2)
def chosen (l : Support) := (cells d).filter (fun i => decide (i ∈ coords d l))
def rest (l : Support) := (cells d).filter (fun i => decide (i ∉ coords d l))

theorem entry (l : Support) (i : Col d) :
    (grid d).tag i ∈ coords d l ↔ i ∈ support d l := by
  have eq : coords d l = (l.map (Effective.read d)).map (grid d).tag := by
    rw [List.map_map]; rfl
  rw [eq]
  simp only [support,List.mem_toFinset,List.mem_map_of_injective (grid d).inj]

theorem chosen_eq (l : Support) : chosen d l = names (within d (support d l)) := by
  rw [chosen,← grid_names,within,names_sub,names,List.filter_map]
  congr 2
  funext i
  simp only [Function.comp_apply,entry]

theorem rest_eq (l : Support) : rest d l = names (outside d (support d l)) := by
  rw [rest,← grid_names,outside,names_sub,names,List.filter_map]
  congr 2
  funext i
  simp only [Function.comp_apply,entry]

#print axioms chosen_eq
#print axioms rest_eq
end
end Bag.Effective.Flat
