import Bag.EffectiveMesh
import Bag.EffectiveFiberLocal

namespace Bag.Effective.Mesh
open Sample Finset Real
open scoped Classical
noncomputable section

variable {I W D : Type} (b : Plan I W) (d : DB I D)
def base (r : D) (v : W → D) := d.T r * (b.names.seq.map (fun w => d.M r (v w))).prod

theorem parts {i j : ℕ} (h : 0 < i * j) : 0 < i ∧ 0 < j :=
  ⟨Nat.pos_of_mul_pos_right h, Nat.pos_of_mul_pos_left h⟩

theorem each_pos {A : Type} {l : List A} {g : A → ℕ} (h : 0 < (l.map g).prod)
    {a : A} (m : a ∈ l) : 0 < g a :=
  Nat.pos_of_ne_zero fun z => h.ne' (List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨a,m,z⟩))

theorem project (u : Assign W D) (h : 0 < row b d u) :
    0 < base b d u.1 u.2 ∧ (∀ w, 0 < d.M u.1 (u.2 w)) ∧
      (∀ l ∈ b.pos, 0 < leaf b d u l) ∧ ∀ l ∈ b.neg, 0 < twig b d u l := by
  unfold row at h
  obtain ⟨a,hk⟩ := parts h
  obtain ⟨c,hl⟩ := parts a
  exact ⟨c,fun w => each_pos (parts c).2 (b.names.all w),fun _ m => each_pos hl m,
    fun _ m => each_pos hk m⟩

variable [Fintype W] [Fintype D]

theorem base_sum (r : D) : ∑ v, base b d r v = d.T r * pick d r ^ b.names.seq.length := by
  have u : b.names.seq.toFinset = univ := by
    ext i; simp only [List.mem_toFinset,b.names.all,mem_univ]
  have card : Fintype.card W = b.names.seq.length :=
    (card_univ.symm.trans ((congrArg Finset.card u.symm).trans (List.toFinset_card_of_nodup b.names.nd)))
  have e : ∀ v : W → D, (b.names.seq.map (fun w => d.M r (v w))).prod = ∏ w, d.M r (v w) :=
    fun v => by rw [←List.prod_toFinset _ b.names.nd,u]
  simp only [base,e,←mul_sum]
  rw [← Fintype.prod_sum (fun _ : W => d.M r)]
  simp [card,pick]

theorem base_total : ∑ u : Assign W D, base b d u.1 u.2 = diagonal b d := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl (fun r _ => base_sum _ _ r)

variable {s : Sample}

omit [Fintype W] [Fintype D] in
theorem whole (y : s.Ω → Assign W D) (hy : Function.Injective y) :
    H (s.obs (fun j => (y j).1) ⊔ s.obs (fun j => (y j).2)) = s.rowEntropy := by
  rw [Var.height,rowEntropy]
  refine s.mean_congr (fun i => ?_)
  have e (j : s.Ω) : (y j).1 = (y i).1 ∧ (y j).2 = (y i).2 ↔ j = i :=
    ⟨fun h => hy (Prod.ext h.1 h.2),fun h => by rw [h]; exact ⟨rfl,rfl⟩⟩
  simp [Var.mass_iff,Var.joint,observed,e]

theorem base_bound (y : s.Ω → Assign W D) (hy : Function.Injective y)
    (h : ∀ i, 0 < row b d (y i)) :
    (∀ i, 0 < d.T (y i).1 * pick d (y i).1 ^ b.names.seq.length) ∧
    s.rowEntropy - H (s.obs fun j => (y j).1) +
      s.logMean (fun i => base b d (y i).1 (y i).2) ≤
      s.logMean (fun i => d.T (y i).1 * pick d (y i).1 ^ b.names.seq.length) := by
  have hv (i : s.Ω) := (project b d _ (h i)).1
  refine ⟨fun i => ?_,?_⟩
  · rw [← base_sum]
    exact (hv i).trans_le (single_le_sum (f:=base b d (y i).1) (fun _ _ => Nat.zero_le _) (mem_univ _))
  · have e := s.cond_weight (fun j => (y j).1) (fun j => (y j).2) (base b d) hv
    simp only [whole y hy,base_sum] at e
    exact e

#print axioms base_sum
#print axioms base_bound
end
end Bag.Effective.Mesh
