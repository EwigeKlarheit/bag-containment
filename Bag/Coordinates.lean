import Bag.Rank

namespace Bag.Rank
noncomputable section
open Finset Module

abbrev Space (K Ω : Type*) [DivisionRing K] := Submodule K (Ix → Ω → K)
variable {K Ω : Type*} [DivisionRing K]

def row (i : Ix) (x : Ω → K) : Ix → Ω → K := Pi.single i x
@[simp] theorem at_row (i : Ix) (x : Ω → K) : row i x i = x := Pi.single_eq_same ..
theorem off_row {i j : Ix} (h : j ≠ i) (x : Ω → K) : row i x j = 0 :=
  Pi.single_eq_of_ne h _

variable [DecidableEq Ω]

def blockMap (K : Type*) [DivisionRing K] (i : Ix) (U : Finset Ω) : (↥U → K) →ₗ[K] Ix → Ω → K where
  toFun x := row i (fun u => if h : u ∈ U then x ⟨u,h⟩ else 0)
  map_add' x y := by
    ext j u; by_cases eq : j = i
    · subst j; simp; split <;> simp
    · simp [off_row eq]
  map_smul' k x := by
    ext j u; by_cases eq : j = i
    · subst j; simp
    · simp [off_row eq]

def proj (K : Type*) [DivisionRing K] (U : Finset Ω) (i : Ix) : Space K Ω :=
  LinearMap.range (blockMap K i U)

variable {i j : Ix} {U W : Finset Ω} {x : Ω → K}

theorem project (h : ∀ u, u ∉ U → x u = 0) : row i x ∈ proj K U i := by
  refine ⟨fun t => x t.val,?_⟩
  change row i _ = row i _
  congr 1
  ext t
  dsimp
  split
  · rfl
  · exact (h _ (by assumption)).symm

theorem read_proj {v : Ix → Ω → K} (h : v ∈ proj K U i) :
    ∃ x, (∀ u, u ∉ U → x u = 0) ∧ v = row i x := by
  obtain ⟨x,rfl⟩ := h
  refine ⟨fun t => if h : t ∈ U then x ⟨t,h⟩ else 0,fun t ht => ?_,rfl⟩
  simp [ht]

theorem proj_mono (K : Type*) [DivisionRing K] (h : U ⊆ W) (i : Ix) :
    proj K U i ≤ proj K W i := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := read_proj hv
  exact project (fun t ht => hx t (fun m => ht (h m)))

theorem proj_pair (K : Type*) [DivisionRing K] (U W : Finset Ω) (i : Ix) :
    proj K (U∪W) i = proj K U i ⊔ proj K W i := by
  refine le_antisymm ?_ (sup_le (proj_mono K subset_union_left i) (proj_mono K subset_union_right i))
  intro v hv
  obtain ⟨x,hx,rfl⟩ := read_proj hv
  let f := fun t => if t ∈ U then x t else 0
  have a : row i f ∈ proj K U i := project (fun t ht => by simp [f,ht])
  have b : row i (x-f) ∈ proj K W i := by
    apply project
    intro t ht; by_cases hu : t ∈ U
    · simp [f,hu]
    · simp [f,hu,hx t (by simp [hu,ht])]
  have eq : row i f + row i (x-f) = row i x := by
    ext j t; by_cases h : j = i
    · subst j; simp
    · simp [off_row h]
  exact eq ▸ Submodule.add_mem_sup a b

variable [Fintype Ω]
theorem size (K : Type*) [DivisionRing K] (U : Finset Ω) (i : Ix) :
    H (proj K U i) = (U.card:ℝ) := by
  have inj : Function.Injective (blockMap K i U) := by
    intro x y h
    funext t
    have eq := congrFun (congrFun h i) t.val
    simpa [blockMap,t.property] using eq
  rw [h_rank,proj,LinearMap.finrank_range_of_inj inj,finrank_pi,Fintype.card_coe]

theorem sep (K : Type*) [DivisionRing K] (h : ∀ x, x ∈ U → x ∉ W) (i : Ix) :
    I (proj K U i) (proj K W i) = 0 := by
  apply zero_inter
  intro v hv hw
  obtain ⟨x,hx,rfl⟩ := read_proj hv
  obtain ⟨y,hy,e⟩ := read_proj hw
  ext j t
  by_cases eq : j = i
  · subst j; by_cases u : t ∈ U
    · rw [e]; simp [hy t (h t u)]
    · simp [hx t u]
  · simp [off_row eq]

def rows (K Ω : Type*) [DivisionRing K] [Fintype Ω] [DecidableEq Ω] :=
  proj K (univ : Finset Ω)

theorem row_mem (i : Ix) (x : Ω → K) : row i x ∈ rows K Ω i :=
  project (fun _ h => False.elim (h (mem_univ _)))

theorem rows_full (K Ω : Type*) [DivisionRing K] [Fintype Ω] [DecidableEq Ω] :
    univ.sup (rows K Ω) = ⊤ := by
  apply top_unique
  intro v _
  have eq : ∑ i, row i (v i) = v := by
    ext j t
    simp [row,Finset.sum_apply,Pi.single_apply,ite_apply]
  rw [← eq]
  exact Submodule.sum_mem _ (fun i _ => (Finset.le_sup (f:=rows K Ω) (mem_univ i)) (row_mem i _))

theorem independent (K Ω : Type*) [DivisionRing K] [Fintype Ω] [DecidableEq Ω] :
    (Charge.tc (rows K Ω)).val = 0 := by
  change ∑ i, H (rows K Ω i) - H (univ.sup (rows K Ω)) = 0
  rw [rows_full,h_rank (⊤ : Space K Ω),finrank_top,finrank_pi_fintype]
  simp [rows,size]

end
end Bag.Rank
