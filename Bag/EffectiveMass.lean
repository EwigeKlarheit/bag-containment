import Bag.EffectiveHeight

/- A lower bound for the *value* of the winning marked query. It uses the
   entropy of the sampled rows instead of counting active domain points. -/
namespace Bag.Effective
open Raw Reg Reg.Control Form Finset Real
open scoped Classical
noncomputable section

variable {I D : Type} [Fintype I] [Fintype D]

theorem large_slice (F : Form I) (m : MarkDB I D) (bad : F.markRight m < F.markLeft m) :
    ∃ t, 2 * F.right (m.slice t) < F.left (m.slice t) ∧ F.left (m.slice t) ≤ F.markLeft m := by
  by_contra! h
  apply not_lt_of_ge _ bad
  apply sum_le_sum; intro t _; apply sum_le_sum; intro b _
  let c := m.L t b * m.u b * m.F t * m.F b
  by_cases hc : c = 0
  · unfold c at hc; rw [hc,zero_mul]; exact Nat.zero_le _
  have em : m.u b ≠ 0 := by
    intro e
    simp [c,e] at hc
  have ub : F.left (m.slice t) ≤ F.markLeft m := by
    calc
      _ ≤ c * F.left (m.slice t) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hc)
      _ ≤ ∑ j, m.L t j * m.u j * m.F t * m.F j * F.left (m.slice t) :=
        single_le_sum (f:=fun j => m.L t j * m.u j * m.F t * m.F j * F.left (m.slice t))
          (fun _ _ => Nat.zero_le _) (mem_univ b)
      _ ≤ _ := single_le_sum
        (f:=fun i => ∑ j, m.L i j * m.u j * m.F i * m.F j * F.left (m.slice i))
        (fun _ _ => Nat.zero_le _) (mem_univ t)
  have pairs : F.left (m.slice t) ≤ 2 * F.right (m.slice t) :=
    le_of_not_gt (fun e => not_lt_of_ge ub (h t e))
  have core : m.F t * m.F b * F.left (m.slice t) ≤
      m.squares * m.u b ^ F.copies * F.right (m.slice t) := by
    by_cases ne : t = b
    · subst b
      have diag : m.F t * m.F t ≤ m.squares := by
        rw [← pow_two]
        exact single_le_sum (f:=fun r => m.F r ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ t)
      rw [mul_assoc m.squares]
      exact Nat.mul_le_mul diag (F.row_bound (m.slice t) (m.A t) (F.a_positive (m.slice t)))
    · have unit : 1 ≤ m.u b ^ F.copies := pow_pos (Nat.pos_of_ne_zero em) _
      calc
        _ ≤ m.F t * m.F b * (2 * F.right (m.slice t)) := Nat.mul_le_mul_left _ pairs
        _ = 2 * (m.F t * m.F b) * 1 * F.right (m.slice t) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (m.off_diagonal ne) unit)
  simpa only [mul_assoc] using Nat.mul_le_mul_left (m.L t b * m.u b) core

theorem mass_gap (F : Form I) (d : DB I D) (gt : 2 * F.right d < F.left d) :
    ∃ (s : Sample) (x : I → s.Var), (∀ i, H (x i) ≤ log (F.left d : ℝ)) ∧
      log 2 < evalList x F.neg - evalList x F.pos := by
  have positive : 0 < F.left d := (Nat.zero_le _).trans_lt gt
  have nz : 0 < ∑ z, F.weight d z := by
    by_contra! e
    simp [Form.left,Nat.eq_zero_of_le_zero e,copies] at positive
  let w := F.weight d
  let s := Forward.sample w nz
  let y := Forward.row w nz
  obtain ⟨p,cap⟩ := Forward.compare y d F
    (Forward.injective w nz) (Forward.row_pos w nz)
    (Forward.restrict_sum w nz _) (Forward.variational w nz)
  have pr : 0 < (F.right d : ℝ) := by exact_mod_cast p
  have strict : log (2 * (F.right d : ℝ)) < log (F.left d : ℝ) :=
    log_lt_log (mul_pos (by norm_num) pr) (by exact_mod_cast gt)
  rw [log_mul (by norm_num) pr.ne'] at strict
  refine ⟨s,Forward.coords y,fun i => ?_,(lt_sub_iff_add_lt.mpr strict).trans_le cap⟩
  have mono : Forward.coords y i ≤ s.obs y :=
    Sample.Var.le (fun {_ _} h => Sample.observed.mpr (congrFun (Sample.observed.mp h) i))
  have upper : (∑ z, F.weight d z) ≤ F.left d := by
    rw [Form.left,copies,pow_succ]
    exact Nat.le_mul_of_pos_left _ (pow_pos nz _)
  have a := s.log_total y w (Forward.row_pos w nz)
  exact (Info.mono mono).trans (a.2.trans
    (log_le_log (by exact_mod_cast a.1) (by exact_mod_cast upper)))

theorem raw_mass (F : Form I) (d : Input (Marked.ar (I:=I)) D)
    (bad : (Marked.right F).eval d < (Marked.left F).eval d) :
    ∃ (s : Sample) (x : I → s.Var),
      (∀ i, H (x i) ≤ log ((Marked.left F).eval d : ℝ)) ∧
      log 2 < evalList x F.neg - evalList x F.pos := by
  rw [Marked.left_decode,Marked.right_decode] at bad
  rw [Marked.left_decode]
  obtain ⟨i,gt,ub⟩ := large_slice _ _ bad
  obtain ⟨s,x,cap,gap⟩ := mass_gap _ _ gt
  have pos := (Nat.zero_le _).trans_lt gt
  exact ⟨s,x,fun j => (cap j).trans
    (log_le_log (by exact_mod_cast pos) (by exact_mod_cast ub)),gap⟩

theorem marked_mass (b : Block) (n t : ℕ) (h : Long b n t)
    (d : Input (Marked.ar (I:=Col (dims b n))) D)
    (bad : (markRight (query b n)).eval d < (markLeft (query b n)).eval d) :
    floorSize t < (markLeft (query b n)).eval d := by
  rw [mark_left,mark_right] at bad
  rw [mark_left]
  obtain ⟨s,x,cap,gap⟩ := raw_mass (inequality b n) d bad
  obtain ⟨a,ha⟩ := lower_entropy _ _ _ t h (gap_transfer b n x gap)
  have lo : 0 < (floorSize t : ℝ) := by unfold floorSize; positivity
  have pos := (Nat.zero_le _).trans_lt bad
  exact_mod_cast (log_lt_log_iff lo (by exact_mod_cast pos)).mp
    (ha.trans_le (cap (slot b a)))

#print axioms marked_mass
end
end Bag.Effective
