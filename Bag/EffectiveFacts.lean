import Bag.EffectiveHeight

namespace Bag.Effective
open Raw Reg Reg.Control Form Finset Real
open scoped Classical
noncomputable section

variable {I D : Type} [Fintype I] [Fintype D]

def facts (d : DB I D) : ℕ := #{x : I → D | 0 < d.A x}

theorem facts_le_mass (d : DB I D) : facts d ≤ ∑ x, d.A x := by
  have e : facts d = ∑ x, if 0 < d.A x then 1 else 0 := by simp [facts]
  rw [e]
  apply sum_le_sum
  intro x _
  split <;> omega

theorem fact_gap (F : Form I) (d : DB I D) (gt : 2 * F.right d < F.left d) :
    ∃ (s : Sample) (x : I → s.Var), 0 < facts d ∧ (∀ i, H (x i) ≤ log (facts d : ℝ)) ∧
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
  let W (x : I → D) : ℕ := if 0 < d.A x then 1 else 0
  have e : ∑ x, W x = facts d := by simp [W,facts]
  have hy (j : s.Ω) : 0 < W (y j) := by
    have h := F.a_positive d (y j) (Forward.row_pos w nz j)
    simp [W,h]
  have m := s.log_total y W hy
  rw [e] at m
  refine ⟨s,Forward.coords y,m.1,fun i => ?_,(lt_sub_iff_add_lt.mpr strict).trans_le cap⟩
  have mono : Forward.coords y i ≤ s.obs y :=
    Sample.Var.le (fun {_ _} h => Sample.observed.mpr (congrFun (Sample.observed.mp h) i))
  exact (Info.mono mono).trans m.2

theorem raw_facts (F : Form I) (d : Input (Marked.ar (I:=I)) D)
    (bad : (Marked.right F).eval d < (Marked.left F).eval d) :
    ∃ (u : D) (s : Sample) (x : I → s.Var),
      0 < facts ((Marked.decode d).slice u) ∧
      (∀ i, H (x i) ≤ log (facts ((Marked.decode d).slice u) : ℝ)) ∧
      log 2 < evalList x F.neg - evalList x F.pos := by
  rw [Marked.right_decode,Marked.left_decode] at bad
  obtain ⟨u,gt⟩ := F.mark_extract _ bad
  exact ⟨u,fact_gap _ _ gt⟩

/-- One tag of the full relation alone contains more than the claimed
    number of distinct positive tuples, hence at least as much total mass. -/
def many (d : Input (Marked.ar (I:=I)) D) (k : ℕ) : Prop :=
  ∃ u : D, k < #{x : I → D | 0 < d (.inr none) (Sum.elim (fun _ => u) x)} ∧
    k < ∑ x : I → D, d (.inr none) (Sum.elim (fun _ => u) x)

theorem marked_facts (b : Block) (n t : ℕ) (h : Long b n t)
    (d : Input (Marked.ar (I:=Col (dims b n))) D)
    (bad : (markRight (query b n)).eval d < (markLeft (query b n)).eval d) :
    many d (floorSize t) := by
  rw [mark_left,mark_right] at bad
  obtain ⟨u,s,x,pos,cap,gap⟩ := raw_facts (inequality b n) d bad
  obtain ⟨a,ha⟩ := lower_entropy _ _ _ t h (gap_transfer b n x gap)
  have lo : 0 < (floorSize t : ℝ) := by unfold floorSize; positivity
  have e : floorSize t < facts ((Marked.decode d).slice u) := by
    exact_mod_cast (log_lt_log_iff lo (by exact_mod_cast pos)).mp
      (ha.trans_le (cap (slot b a)))
  exact ⟨u,e,e.trans_le (facts_le_mass _)⟩

theorem no_witness_bound (f : Syntax → ℕ) (hf : Computable f) :
    ∃ z, (markLeft z).Standard ∧ (markRight z).Standard ∧
      ¬(markLeft z).SetInput (markRight z) ∧
      ∀ (D : Type) [Fintype D] (d : Input (Marked.ar (I:=Col z.1)) D),
        (markRight z).eval d < (markLeft z).eval d → f z < Fintype.card D ∧ many d (f z) := by
  obtain ⟨c,hc⟩ := unbounded_clock
  obtain ⟨i,t,hs,ht,gt⟩ := hc _ (hf.comp ((pr_query c).comp pr_two).to_comp)
  refine ⟨_,(mark_standard c _).1,(mark_standard c _).2,mark_counterexample c _ hs,?_⟩
  intro D _ d bad
  have e := gt.trans_le (below_floor t)
  obtain ⟨u,h1,h2⟩ := marked_facts c _ t ht d bad
  exact ⟨e.trans (marked_lower c _ t ht d bad),u,e.trans h1,e.trans h2⟩

#print axioms marked_facts
#print axioms no_witness_bound
end
end Bag.Effective
