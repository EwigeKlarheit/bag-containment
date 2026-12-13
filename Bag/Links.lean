import Bag.Coordinates
namespace Bag.Rank
noncomputable section
open Equiv Finset
variable {Ω K : Type*} [DivisionRing K] {i j k : Ix}

def linkMap (K : Type*) [DivisionRing K] (g : Perm Ω) (i j : Ix) :
    (Ω → K) →ₗ[K] (Ix → Ω → K) where
  toFun x := row i x - row j (x ∘ g)
  map_add' x y := by ext k t; simp [row,Pi.single_apply,ite_apply]; split_ifs <;> abel
  map_smul' a x := by ext k t; simp [row,Pi.single_apply,ite_apply]; split_ifs <;> simp [mul_sub]

def link (K : Type*) [DivisionRing K] (g : Perm Ω) : Arr (Space K Ω) :=
  fun i j => (linkMap K g i j).range

theorem link_mem (i j : Ix) (g : Perm Ω) (x : Ω → K) :
    row i x - row j (x ∘ g) ∈ link K g i j := ⟨x,rfl⟩

theorem rev_le (K : Type*) [DivisionRing K] (g : Perm Ω) (i j : Ix) :
    link K g i j ≤ link K g⁻¹ j i := by
  rintro _ ⟨x,rfl⟩
  have p := (link K g⁻¹ j i).neg_mem (link_mem j i g⁻¹ (x ∘ g))
  have eq : x ∘ g ∘ ⇑g⁻¹ = x := by funext t; simp
  change -(row j (x ∘ g) - row i (x ∘ g ∘ ⇑g⁻¹)) ∈ _ at p
  rw [eq,neg_sub] at p
  exact p

theorem rev (K : Type*) [DivisionRing K] (g : Perm Ω) (i j : Ix) :
    link K g i j = link K g⁻¹ j i :=
  le_antisymm (rev_le K g i j) (by simpa only [inv_inv] using rev_le K g⁻¹ j i)

theorem compose (K : Type*) [DivisionRing K] (g h : Perm Ω) (i j k : Ix) :
    link K (g*h) i k ≤ link K g i j ⊔ link K h j k := by
  rintro _ ⟨x,rfl⟩
  have p := Submodule.add_mem_sup (link_mem i j g x) (link_mem j k h (x ∘ g))
  rw [sub_add_sub_cancel] at p
  exact p

variable [DecidableEq Ω] [Fintype Ω]

theorem by_rows (K : Type*) [DivisionRing K] (g : Perm Ω) (i j : Ix) :
    link K g i j ≤ rows K Ω i ⊔ rows K Ω j := by
  rintro _ ⟨x,rfl⟩
  exact Submodule.sub_mem _ (Submodule.mem_sup_left (row_mem i x))
    (Submodule.mem_sup_right (row_mem j (x ∘ g)))

theorem left_decode (K : Type*) [DivisionRing K] (g : Perm Ω) (i j : Ix) :
    rows K Ω i ≤ link K g i j ⊔ rows K Ω j := by
  intro y hy
  obtain ⟨x,_,rfl⟩ := read_proj hy
  have p := Submodule.add_mem_sup (link_mem i j g x) (row_mem j (x ∘ g))
  rwa [sub_add_cancel] at p

theorem link_free (K : Type*) [DivisionRing K] (g : Perm Ω) (ne : i ≠ j) :
    I (link K g i j) (rows K Ω j) = 0 := by
  apply zero_inter
  rintro _ ⟨x,rfl⟩ h
  obtain ⟨y,_,eq⟩ := read_proj h
  have eq' := congrFun eq i
  change (row i x - row j (x ∘ g)) i = row j y i at eq'
  have z : x = 0 := by simpa [off_row ne] using eq'
  subst x
  change row i 0 - row j ((0:Ω → K) ∘ g) = 0
  have t : ((0:Ω → K) ∘ g) = 0 := rfl
  rw [t]; simp [row]

theorem links_good {b : Frame (Space K Ω)} (bx : b.x = rows K Ω)
    (be : b.E = link K (1:Perm Ω)) (g : Perm Ω) : Good b 0 (link K g) := by
  constructor
  · intro i j ne
    refine ⟨ne,?_,?_,?_,?_,?_⟩
    · rw [bx]; exact c_le (by_rows K g i j)
    · rw [bx]; exact c_le (left_decode K g i j)
    · rw [bx,rev K g]; exact c_le (left_decode K g⁻¹ j i)
    · rw [bx,rev K g]; exact (link_free K g⁻¹ ne.symm).le
    · rw [bx]; exact (link_free K g ne).le
  · intro i j k _ _ _
    rw [be]
    apply c_le
    simpa only [one_mul] using compose K 1 g i j k
  · intro i j k _ _ _
    rw [be]
    apply c_le
    simpa only [mul_one] using compose K g 1 i j k

end
end Bag.Rank
