import Bag.EffectiveMeshBalance
import Bag.EffectiveFiberMinus

namespace Bag.Effective.Mesh
open Sample Finset Real Form
open scoped Classical
noncomputable section
variable {I W D : Type} (b : Plan I W) (d : DB I D) [Fintype W] [Fintype D]

theorem entropy {s : Sample} (y : s.Ω → Assign W D) (hy : Function.Injective y)
    (h : ∀ j, 0 < row b d (y j)) :
    0 < right b d ∧
      (b.copies:ℝ) * (s.rowEntropy + s.logMean (fun j => row b d (y j))) -
        log (right b d : ℝ) ≤
          evalList (atoms b y) b.form.neg - evalList (atoms b y) b.form.pos := by
  let R := s.obs (fun j => (y j).1)
  let Hs := fun l : List I => H (l.toFinset.sup (atoms b y))
  have hm j := (project b d _ (h j)).2.1
  have hl j := (project b d _ (h j)).2.2.1
  have hr j := (project b d _ (h j)).2.2.2
  have hb j := (project b d _ (h j)).1
  have hpp (j) : 0 < (b.pos.map (leaf b d (y j))).prod := (parts (parts (h j)).1).2
  have hmm (j) : 0 < (b.neg.map (twig b d (y j))).prod := (parts (h j)).2
  obtain ⟨v,up⟩ := balance b.pos (fun j => leaf b d (y j)) (fun j => plus b d (y j).1)
    Hs (fun _ => 0) b.copies hl (by
      intro l m
      rw [sub_zero]
      exact plus_bound b d y l hm (fun j => hl j l m))
  obtain ⟨w,down⟩ := balance b.neg (fun j => twig b d (y j)) (fun j => minus b d (y j).1)
    (fun _ => H R) Hs b.copies hr (fun l m => minus_bound b d y l m (fun j => hr j l m))
  obtain ⟨u,cent⟩ := center_bound b d y hy h
  have roots_pos (j) : 0 < roots b d (y j).1 := by
    rw [as_product]; exact Nat.mul_pos (Nat.mul_pos (u j) (v j)) (w j)
  have top := s.weight_bound (fun j => (y j).1) (roots b d) roots_pos
  change H R + s.logMean (fun j => roots b d (y j).1) ≤ log (right b d : ℝ) at top
  simp only [as_product] at top
  rw [s.logMean_mul _ _ (fun j => Nat.mul_pos (u j) (v j)) w,
      s.logMean_mul _ _ u v] at top
  have pos : 0 < right b d := by
    obtain ⟨i⟩ := s.outcome_exists
    exact (roots_pos i).trans_le (single_le_sum (f:=roots b d) (fun _ _ => Nat.zero_le _) (mem_univ _))
  refine ⟨pos,?_⟩
  change (b.copies:ℝ) * (s.rowEntropy + s.logMean (fun j =>
    base b d (y j).1 (y j).2 * (b.pos.map (leaf b d (y j))).prod * (b.neg.map (twig b d (y j))).prod)) -
    log (right b d : ℝ) ≤ _
  rw [s.logMean_mul _ _ (fun j => Nat.mul_pos (hb j) (hpp j)) hmm,
      s.logMean_mul _ _ hb hpp]
  have scalar (l : List (List I)) (r : ℝ) :
      (l.map (fun _ => r)).sum = l.length * r := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,ih]; ring
  rw [scalar,mul_zero,sub_zero] at up
  rw [scalar] at down
  simp only [evalList,Plan.form,List.map_map,Function.comp_def]
  unfold Hs at up down
  change (b.copies:ℝ) * (s.rowEntropy - H R + _) ≤ _ at cent
  have c : (b.copies:ℝ) = b.neg.length + (1:ℝ) := by simp [Plan.copies]
  rw [c] at up down cent ⊢
  linarith only [up,down,cent,top]

theorem gap (ge : 2 * right b d < left b d) :
    ∃ (s : Sample) (x : I → s.Var), (∀ i, H (x i) ≤ log (Fintype.card D : ℝ)) ∧
      log 2 < evalList x b.form.neg - evalList x b.form.pos := by
  have nz : 0 < ∑ u, row b d u := by
    by_contra! e
    simp [left,Nat.eq_zero_of_le_zero e,Plan.copies] at ge
  let w := row b d
  let y := Forward.row w nz
  let s := Forward.sample w nz
  obtain ⟨hr,hi⟩ := entropy b d y (Forward.injective w nz) (Forward.row_pos w nz)
  refine ⟨s,atoms b y,fun i => s.log_alphabet (fun j => (y j).2 (b.atom i)),?_⟩
  apply lt_of_lt_of_le _ hi
  change log 2 < b.copies * (s.rowEntropy +
    s.mean (fun i => log (w (y i) : ℝ))) - log (right b d : ℝ)
  rw [← Forward.variational w nz,←log_pow,←Nat.cast_pow,lt_sub_iff_add_lt,
    ← log_mul (by norm_num) (by exact_mod_cast hr.ne')]
  exact log_lt_log (by positivity) (by exact_mod_cast ge)

#print axioms entropy
#print axioms gap
end
end Bag.Effective.Mesh
