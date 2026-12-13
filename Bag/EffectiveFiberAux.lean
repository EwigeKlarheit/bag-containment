import Bag.EffectiveMeshSpace

/- Shared auxiliary symbols in the reverse model. A cell retains its
   role, so any compatible projection or union is determined uniquely
   *for each requested role*, even though the symbols are shared. -/
namespace Bag.Effective.Mesh.Grid.Aux
open Finset
open scoped Classical
noncomputable section

variable {I W D : Type} (b : Plan I W) (π : W → Finset I)

def M (t z : X π D) : ℕ :=
  if ∃ (r : I → D) (w : W), t = enc π r ∧ z = atCell π r w then 1 else 0

def G (z x : X π D) : ℕ :=
  if ∃ (r : I → D) (w u : W), z = atCell π r w ∧ x = atCell π r u ∧
      π u ⊆ π w then 1 else 0

def K (t x y : X π D) : ℕ := M π t x * M π t y

def L (x y z : X π D) : ℕ :=
  if ∃ (r : I → D) (w u v : W), x = atCell π r w ∧ y = atCell π r u ∧
      z = atCell π r v ∧ π v ⊆ π w ∪ π u then 1 else 0

def B (z : X π D) : ℕ :=
  if ∃ r : I → D, z = atCell π r (b.node []) then 1 else 0

theorem M_le (t z : X π D) : M π t z ≤ 1 := by unfold M; split <;> decide
theorem G_le (z x : X π D) : G π z x ≤ 1 := by unfold G; split <;> decide
theorem K_le (t x y : X π D) : K π t x y ≤ 1 := Nat.mul_le_mul (M_le π t x) (M_le π t y)
theorem L_le (x y z : X π D) : L π x y z ≤ 1 := by unfold L; split <;> decide
theorem B_le (z : X π D) : B b π z ≤ 1 := by unfold B; split <;> decide

theorem M_eq (r : I → D) (w : W) : M π (enc π r) (atCell π r w) = 1 :=
  if_pos ⟨r,w,rfl,rfl⟩
theorem G_eq (r : I → D) (w u : W) (h : π u ⊆ π w) :
    G π (atCell π r w) (atCell π r u) = 1 :=
  if_pos ⟨r,w,u,rfl,rfl,h⟩
theorem K_eq (r : I → D) (w u : W) : K π (enc π r) (atCell π r w) (atCell π r u) = 1 :=
  by rw [K,M_eq,M_eq,one_mul]
theorem L_eq (r : I → D) (w u v : W) (h : π v ⊆ π w ∪ π u) :
    L π (atCell π r w) (atCell π r u) (atCell π r v) = 1 :=
  if_pos ⟨r,w,u,v,rfl,rfl,rfl,h⟩
theorem B_eq (r : I → D) : B b π (atCell π r (b.node [])) = 1 :=
  if_pos ⟨r,rfl⟩

theorem same_role {r s : I → D} {w u : W} (h : atCell π r w = atCell π s u) : w = u :=
  (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj h))).1

theorem atCell_inj (r : I → D) : Function.Injective (atCell π r) :=
  fun _ _ => same_role π

theorem match_coord {r s : I → D} {w : W} (h : atCell π r w = atCell π s w)
    (i : I) (m : i ∈ π w) : r i = s i :=
  congrFun (cell_inj π w h) ⟨i,m⟩

theorem cell_of_match {r s : I → D} (w : W) (h : ∀ i ∈ π w, r i = s i) :
    atCell π r w = atCell π s w :=
  congrArg (cell π w) (funext (fun i => h i.val i.property))

/-- Every output permitted by the shared projection symbol is one of
    the cells of the current row, even if witnessed by a different row. -/
theorem G_cover (r : I → D) (w : W) (x : X π D) :
    G π (atCell π r w) x ≤ M π (enc π r) x := by
  unfold G
  split
  next h =>
    obtain ⟨s,a,u,e,rfl,h⟩ := h
    obtain rfl := same_role π e
    rw [← cell_of_match π u (fun i m => match_coord π e i (h m)),M_eq]
  next => exact Nat.zero_le _

theorem L_cover (r : I → D) (w u : W) (z : X π D) :
    L π (atCell π r w) (atCell π r u) z ≤ M π (enc π r) z := by
  unfold L
  split
  next h =>
    obtain ⟨s,a,c,v,e,f,rfl,h⟩ := h
    obtain rfl := same_role π e
    obtain rfl := same_role π f
    have match_v : atCell π r v = atCell π s v := by
      apply cell_of_match
      intro i m
      rcases mem_union.mp (h m) with hw|hu
      · exact match_coord π e i hw
      · exact match_coord π f i hu
    rw [← match_v,M_eq]
  next => exact Nat.zero_le _

variable [Fintype W] [Fintype I] [Fintype D]

theorem sum_aux_eq (r : I → D) (f : X π D → ℕ) :
    ∑ z, M π (enc π r) z * f z = ∑ w, f (atCell π r w) := by
  let S := univ.image (atCell π r)
  have no (z : X π D) (h : z ∉ S) : M π (enc π r) z = 0 := by
    unfold M
    apply if_neg
    rintro ⟨s,w,e,rfl⟩
    obtain rfl := enc_inj π e
    exact h (mem_image.mpr ⟨w,mem_univ _,rfl⟩)
  rw [← sum_subset (subset_univ S) (fun z _ hz => by rw [no z hz,zero_mul])]
  unfold S
  rw [sum_image (atCell_inj π r).injOn]
  exact sum_congr rfl fun w _ => by rw [M_eq,one_mul]

theorem sum_aux (r : I → D) (f : X π D → ℕ) :
    ∑ z, M π (enc π r) z * f z ≤ ∑ w, f (atCell π r w) :=
  (sum_aux_eq π r f).le

theorem pick_le (r : I → D) : ∑ z, M π (enc π r) z ≤ Fintype.card W := by
  simpa using sum_aux π r (fun _ => 1)

theorem pull_le (r : I → D) :
    ∑ z, M π (enc π r) z * ∑ x, G π z x ≤ Fintype.card W ^ 2 := by
  rw [sum_aux_eq]
  calc
    _ ≤ ∑ _ : W, Fintype.card W := sum_le_sum fun w _ =>
      (sum_le_sum fun x _ => G_cover π r w x).trans (pick_le π r)
    _ = _ := by simp [sq]

theorem push_le (r : I → D) :
    ∑ x, ∑ y, K π (enc π r) x y * ∑ z, L π x y z ≤ Fintype.card W ^ 3 := by
  simp only [K,mul_assoc,← mul_sum]
  rw [sum_aux_eq]
  calc
    _ ≤ ∑ _ : W, ∑ _ : W, Fintype.card W := by
      apply sum_le_sum
      intro w _
      rw [sum_aux_eq]
      exact sum_le_sum fun u _ =>
        (sum_le_sum fun z _ => L_cover π r w u z).trans (pick_le π r)
    _ = _ := by simp [pow_succ, mul_assoc]

theorem sum_B (hv : Views b π) : ∑ z : X π D, B b π z ≤ 1 := by
  rcases isEmpty_or_nonempty (I → D) with empty|ne
  · have zero (z : X π D) : B b π z = 0 := if_neg fun ⟨r,_⟩ => isEmptyElim r
    simp [zero]
  obtain ⟨r⟩ := ne
  rw [sum_eq_single (atCell π r (b.node []))]
  · exact B_le _ _ _
  · intro z _ h
    apply if_neg
    rintro ⟨s,rfl⟩
    exact h (cell_of_match π _ fun i hi => by rw [hv.base] at hi; simp at hi)
  · simp

#print axioms M_le
#print axioms G_le
#print axioms K_le
#print axioms L_le
#print axioms B_le
#print axioms M_eq
#print axioms G_eq
#print axioms K_eq
#print axioms L_eq
#print axioms B_eq
#print axioms same_role
#print axioms atCell_inj
#print axioms match_coord
#print axioms cell_of_match
#print axioms G_cover
#print axioms L_cover
#print axioms sum_aux_eq
#print axioms sum_aux
#print axioms pick_le
#print axioms pull_le
#print axioms push_le
#print axioms sum_B
end
end Bag.Effective.Mesh.Grid.Aux
