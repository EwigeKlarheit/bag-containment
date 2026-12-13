import Bag.Collision
namespace Bag.Sample.Var
open Real
noncomputable section
variable {s : Sample} (z m : s.Var)

def bucket := Classical.choose (z.one_hash m)
def noise := m.R (z.bucket m)
def slack (δ : ℝ) := extra δ + log 2 + exp 1 + δ * C z m

theorem positive_slack {δ : ℝ} (d : 0 < δ) : 0 ≤ z.slack m δ :=
  add_nonneg (add_nonneg (add_nonneg (extra_nonneg d) (log_nonneg (by norm_num))) (exp_pos _).le)
    (mul_nonneg d.le (c0 _ _))

theorem floors (u : s.Var) : C z m - exp 1 ≤ C (z.noise m) (m.L u) := by
  have t : C z m - exp 1 ≤ C (z.bucket m) m := (Classical.choose_spec (z.one_hash m)).1
  apply le_trans t
  rw [← m.independent (z.bucket m)]
  exact c_ant (pull_le m.fst (full_le u))

theorem budget {δ : ℝ} (d : 0 < δ) :
    H (z.noise m) ≤ C z m + z.slack m δ - exp 1 ∧
    C (z.noise m) (m.R z) ≤ z.slack m δ - exp 1 := by
  obtain ⟨a,b⟩ := (Classical.choose_spec (z.one_hash m)).2 δ d
  change H (z.bucket m) ≤ _ at a
  change C (z.bucket m) z ≤ _ at b
  rw [noise,R,R,m.law₂.entropy,m.law₂.conditional,slack]
  constructor <;> linarith only [a,b,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

/-- Contract the bucket. All old conditional quantities move by at most the
    indicated absolute error. No independence assumption on U or V. -/
theorem preserved (u v : s.Var) {δ : ℝ} (d : 0 < δ) :
    C u v - z.slack m δ ≤ C (m.L u) (m.L v ⊔ z.noise m) ∧
    C (m.L u) (m.L v ⊔ z.noise m) ≤ C u v := by
  have id : C (m.L u) (m.L v) = C u v := m.law₁.conditional u v
  have q := z.floors m (u ⊔ v)
  change C z m - exp 1 ≤ C (z.noise m) (m.L u ⊔ m.L v) at q
  have j := j_eq (m.L u) (z.noise m) (m.L v)
  rw [j_sym,j_eq,sup_comm (z.noise m) (m.L v),id] at j
  constructor
  · linarith only [j,q,che (z.noise m) (m.L v),(z.budget m d).1]
  exact (c_ant le_sup_left).trans_eq id

theorem compared {u : s.Var} (p : u ≤ m) : C (m.R z) (m.L u) = C z u := by
  rw [m.same_on p]; exact m.law₂.conditional z u

theorem contraction (u : s.Var) (p : u ≤ m) {δ : ℝ} (d : 0 < δ) :
    C z u - C z m - z.slack m δ ≤ C (m.R z) (m.L u ⊔ z.noise m) ∧
    C (m.R z) (m.L u ⊔ z.noise m) ≤ C z u - C z m + z.slack m δ := by
  have j := j_eq (m.R z) (z.noise m) (m.L u)
  rw [j_sym,j_eq,sup_comm (z.noise m) (m.L u),z.compared m p] at j
  obtain ⟨a,b⟩ := z.budget m d
  have q := z.floors m u
  have f := c_ant (a:=z.noise m) (le_sup_left : m.R z ≤ m.R z ⊔ m.L u)
  constructor
  · linarith only [j,che (z.noise m) (m.L u),a,exp_pos 1,c0 (z.noise m) (m.R z ⊔ m.L u)]
  linarith only [j,f,b,q]

theorem contracted_bound (u : s.Var) (p : u ≤ m) :
    C (m.R z) (m.L u ⊔ z.noise m) ≤ C z u := (c_ant le_sup_left).trans_eq (z.compared m p)

#print axioms preserved
#print axioms contraction
end
end Bag.Sample.Var
