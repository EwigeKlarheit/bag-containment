import Bag.Probability

namespace Bag.Sample
open Finset Real
open scoped Classical
noncomputable section
variable {s : Sample}
namespace Var

theorem sweep (a : s.Var) (S : Finset s.Ω) (f : s.Ω → ℝ) :
    ∑ i ∈ S, f i * a.mass i =
    ∑ j, s.p j * (∑ i ∈ S ∩ a.fiber j, f i) := by
  simp only [mass_iff,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j _
  have eq : S ∩ a.fiber j = S.filter (fun i => a.same j i) := by
    ext i
    simp only [mem_inter,member,mem_filter]
    exact and_congr_right (fun _ => ⟨fun h=>sym h,fun h=>sym h⟩)
  rw [eq,sum_filter]
  exact sum_congr rfl fun i _ => by split <;> simp [mul_comm]

theorem unit_mass (a b c : s.Var) (j : s.Ω) :
    (∑ i ∈ (a ⊔ c).fiber j, s.p i / (a ⊔ b ⊔ c).mass i * (b ⊔ c).mass i) ≤ c.mass j := by
  rw [sweep,c.mass_iff]
  apply sum_le_sum
  intro k _
  let S := (a ⊔ c).fiber j ∩ (b ⊔ c).fiber k
  have facts {x : s.Ω} (hx : x ∈ S) :
      (a.same x j ∧ c.same x j) ∧ (b.same x k ∧ c.same x k) := by
    simpa only [S,mem_inter,member,joint] using hx
  split
  next h =>
    have bound' := (a ⊔ b ⊔ c).bound S (by
      intro u hu v hv
      have p := facts hu
      have q := facts hv
      exact ⟨⟨trans p.1.1 (sym q.1.1),trans p.2.1 (sym q.2.1)⟩,trans p.1.2 (sym q.1.2)⟩)
    exact (mul_le_mul_of_nonneg_left bound' (s.pos k).le).trans_eq (mul_one _)
  next h =>
    have emp : S = ∅ := eq_empty_of_forall_notMem (by
      intro u hu
      exact h (trans (sym (facts hu).2.2) (facts hu).1.2))
    change s.p k * ∑ i ∈ S, _ ≤ _
    rw [emp,sum_empty,mul_zero]

theorem sub_mass (a b c : s.Var) : ∑ i, s.p i / (a ⊔ b ⊔ c).mass i *
    ((a ⊔ c).mass i * (b ⊔ c).mass i / c.mass i) ≤ 1 := by
  let f := fun i => (s.p i / (a ⊔ b ⊔ c).mass i * (b ⊔ c).mass i) / c.mass i
  have fact (j : s.Ω) : ∑ i ∈ (a ⊔ c).fiber j, f i ≤ 1 := by
    calc
      _ = ∑ i ∈ (a ⊔ c).fiber j, (s.p i / (a ⊔ b ⊔ c).mass i * (b ⊔ c).mass i) / c.mass j := by
        exact sum_congr rfl (fun i hi => by unfold f; rw [mass_eq (joint.mp (member.mp hi)).2])
      _ ≤ _ := by rw [← sum_by,div_le_one (c.mpos j)]; exact unit_mass a b c j
  calc
    _ = ∑ i, f i * (a ⊔ c).mass i := sum_congr rfl (fun i _ => by unfold f; ring)
    _ ≤ ∑ i, s.p i := by
      rw [sweep]
      exact sum_le_sum fun i _ => by
        rw [univ_inter]; exact (mul_le_mul_of_nonneg_left (fact i) (s.pos i).le).trans_eq (mul_one _)
    _ = 1 := s.norm

theorem sub (a b c : s.Var) : (a ⊔ b ⊔ c).ent + c.ent ≤ (a ⊔ c).ent + (b ⊔ c).ent := by
  let q := fun i => (a ⊔ c).mass i * (b ⊔ c).mass i / c.mass i
  have h := (a ⊔ b ⊔ c).gibbs q (fun i =>
    div_pos (mul_pos (mpos _ i) (mpos _ i)) (mpos _ i)) (sub_mass a b c)
  apply (le_sub_iff_add_le).mp
  refine h.trans_eq ?_
  rw [ent,ent,ent,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have p := (a ⊔ c).mpos i
  have t := (b ⊔ c).mpos i
  unfold q
  rw [log_div (mul_pos p t).ne' (c.mpos i).ne',log_mul p.ne' t.ne']
  ring

end Var

instance info : Info s.Var where
  H := Var.ent
  zero := by simp [Var.ent,Var.mass_bot]
  mono {a b} h := s.mean_mono (f:=fun i => -log (a.mass i)) (g:=fun i => -log (b.mass i))
    (fun i => neg_le_neg (Real.log_le_log (b.mpos i) (Var.mant h i)))
  sub := Var.sub

namespace Var
theorem height (a : s.Var) : H a = s.mean (fun i => -log (a.mass i)) := rfl

def prob (a m : s.Var) (i : s.Ω) := (a ⊔ m).mass i / m.mass i

theorem positive (a m : s.Var) (i : s.Ω) : 0 < a.prob m i :=
  div_pos (mpos _ _) (mpos _ _)

theorem max_one (a m : s.Var) (i : s.Ω) : a.prob m i ≤ 1 :=
  (div_le_one (m.mpos i)).mpr (mant le_sup_right i)

theorem given (a m : s.Var) : C a m = s.mean (fun i => -log (a.prob m i)) := by
  rw [C,height,height,← mean_sub]
  exact s.mean_congr (fun i => by rw [prob,log_div ((a⊔m).mpos i).ne' (m.mpos i).ne']; ring)

#print axioms sub
end Var
end
end Bag.Sample
