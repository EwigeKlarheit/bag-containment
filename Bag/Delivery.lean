import Bag.Links
namespace Bag.Rank
noncomputable section
open Equiv Finset

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
variable {g : Perm Ω} {U V W : Finset Ω} {i j : Ix}
variable (K : Type*) [DivisionRing K]

omit [Fintype Ω] in
theorem decode (send : ∀ p ∈ U, g p ∈ V) (i j : Ix) :
    proj K U j ≤ proj K V i ⊔ link K g i j := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := read_proj hv
  have uniform : ∀ p, p ∉ V → (x ∘ ⇑(g⁻¹)) p = 0 := by
    intro p hp; apply hx
    intro h
    have h' := send _ h
    apply hp
    simpa using h'
  have a : row i (x ∘ ⇑(g⁻¹)) ∈ proj K V i := project uniform
  have b := link_mem i j g (x ∘ ⇑(g⁻¹))
  have eq : (x ∘ ⇑g⁻¹) ∘ g = x := by funext t; simp
  rw [eq] at b
  have h := Submodule.sub_mem (proj K V i ⊔ link K g i j)
    (Submodule.mem_sup_left a) (Submodule.mem_sup_right b)
  rwa [sub_sub_cancel] at h

theorem deliver (send : ∀ p ∈ U, g p ∈ V) :
    Carry (link K g) (proj K U) (proj K V) 0 :=
  fun {_ _} _ => c_le (decode K send _ _)

theorem partial_delivery (sub : W ⊆ U) (send : ∀ p ∈ W, g p ∈ V) (i j : Ix) :
    C (proj K U j) (proj K V i ⊔ link K g i j) ≤ (U.card:ℝ) - (W.card:ℝ) := by
  rw [given,size]
  have m := Info.mono (le_inf (proj_mono K sub j) (decode K send i j))
  rw [size] at m
  exact sub_le_sub le_rfl m

theorem overlap (ne : i ≠ j) (sub : W ⊆ U) (send : ∀ p ∈ W, g p ∈ V) :
    (W.card:ℝ) ≤ J (proj K V i) (proj K U j) (link K g i j) := by
  have f := i_grow (proj K U j) (link K g i j) (rows K Ω j)
  rw [sup_eq_right.mpr (show proj K U j ≤ rows K Ω j from proj_mono K (subset_univ U) j), i_sym (rows K Ω j),
    link_free K g ne, i_eq] at f
  rw [size] at f
  rw [j_sym,j_eq]
  linarith only [f,partial_delivery K sub send i j]

omit [DecidableEq Ω]

theorem latin_two (g : Perm Ω) :
    Two (link K g) (link K g) (link K (g*g)) 0 :=
  fun {_ _ _} _ _ _ => c_le (compose K g g _ _ _)

theorem latin_cube (g : Perm Ω) :
    Cube (link K g) (link K (g*(g*g))) 0 :=
  fun {i h l j} _ _ _ _ _ _ => c_le ((compose K g (g*g) i h j).trans
    (sup_le_sup le_rfl (compose K g g h l j)))

theorem latin_square {a b : Perm Ω} (eq : g*a=b*g) :
    Box (link K g) (link K a) (link K b) 0 := by
  intro i h l j _ _ _ _ _ _
  have eq' : g * (a*g⁻¹) = b := by rw [← mul_assoc,eq,mul_inv_cancel_right]
  apply c_le
  have r := (compose K g (a*g⁻¹) i h j).trans (sup_le_sup le_rfl (compose K a g⁻¹ h l j))
  rw [eq',← rev K g j l] at r
  exact r

end
end Bag.Rank
