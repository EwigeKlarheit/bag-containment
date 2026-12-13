import Bag.Device

namespace Bag

variable {α : Type*} [SemilatticeSup α] [OrderBot α] [Info α] [Extract α]
variable {b : Frame α} {P : ℝ} {s : Start b (4*P)} {Z : Ix → α}

/-- A geometric majorant. It permits a growth proof without an infinite sum. -/
noncomputable def budget (P : ℝ) (n : ℕ) : ℝ := 20000*(10^20 * (4*P))*((3:ℝ)/2)^n

theorem budget_step (hp : 0 ≤ P) (n : ℕ) :
    10000*scale (4*P) (1+n/128) + budget P (n+1) ≤ 2 * budget P n := by
  have r : (10:ℝ)^20 ≤ ((3:ℝ)/2)^128 := by norm_num
  have p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^20) r (n/128)
  rw [← pow_mul ((3:ℝ)/2) 128 (n/128)] at p
  have q := p.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2) (Nat.mul_div_le n 128))
  have q' := mul_le_mul_of_nonneg_right q hp
  unfold scale budget
  rw [pow_add,pow_one,pow_succ ((3:ℝ)/2) n]
  linarith only [q']

/-- The program trace only supplies facts for each actual executed step.
    It does not supply any estimates about products of large powers. -/
structure Trace (s : Start b (4*P)) (Z : Ix → α) where
  states : ℕ → Ix → α
  u : ℕ → ℕ
  v : ℕ → ℕ
  u0 : u 0 = 0
  v0 : v 0 = 0
  loc : LocalVar b (4*P) Z

namespace Trace
variable (r : Trace s Z)

def executed (t : ℕ) : Prop :=
  Nonempty (Event s (r.states t) (r.states (t+1)) Z (r.u t) (r.v t)
    (r.u (t+1)) (r.v (t+1)) (1+t/128))

def signal : ℝ := J (r.states 0 0) (Z 1) (s.zero 0 1)

theorem finite_growth (n : ℕ) (events : ∀ t < n, r.executed t) :
    ∃ i j : Ix, i ≠ j ∧
      2^n * (r.signal - 10^30*P) + budget P n ≤
        J (r.states n i) (Z j) (s.W (r.u n) (r.v n) i j) := by
  have hp : 0 ≤ P := by linarith only [s.base.pos]
  induction n with
  | zero =>
    refine ⟨0,1,by decide,?_⟩
    rw [r.u0,r.v0,s.W00,pow_zero]
    unfold signal budget
    rw [pow_zero]
    linarith only [hp]
  | succ n ih =>
    obtain ⟨h,l,hl,low⟩ := ih (fun t ht => events t (by omega))
    obtain ⟨ev⟩ := events n (by omega)
    obtain ⟨i,j,ij,bound⟩ := advance ev r.loc hl
    refine ⟨i,j,ij,?_⟩
    rw [pow_succ]
    linarith only [low,bound,budget_step hp n]

/-- The finite-trace entropy lower bound used for the domain theorem. -/
theorem large (n : ℕ) (events : ∀ t < n, r.executed t)
    (margin : 1+10^30*P < r.signal) :
    ∃ i : Ix, (2:ℝ)^n < H (r.states n i) := by
  have hp : 0 ≤ P := by linarith only [s.base.pos]
  obtain ⟨i,j,_,lo⟩ := r.finite_growth n events
  refine ⟨i,?_⟩
  have more := mul_lt_mul_of_pos_left margin (show 0 < (2:ℝ)^n by positivity)
  have pos : 0 ≤ budget P n := by unfold budget; positivity
  linarith only [more,pos,lo,jh (r.states n i) (Z j) (s.W (r.u n) (r.v n) i j)]

/-- The nonhalting direction of (75), in the information algebra.
    No computability or entropy-realizability axioms are imported. -/
theorem infinite (events : ∀ t, r.executed t) : r.signal ≤ 10^30*P := by
  have hp : 0 ≤ P := by linarith only [s.base.pos]
  by_contra! short
  have pos := sub_pos.mpr short
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt
    ((b.D+8*P)/(r.signal-10^30*P)) (show (1:ℝ)<2 by norm_num)
  rw [div_lt_iff₀ pos] at hn
  obtain ⟨i,j,_,lo⟩ := r.finite_growth n (fun t _ => events t)
  have high := jh (Z j) (r.states n i) (s.W (r.u n) (r.v n) i j)
  rw [j_sym] at high
  have zbound := h_eq (Z j) (b.x j)
  have zle := Info.mono (show Z j ≤ Z j ⊔ b.x j from le_sup_left)
  have pos' : 0 ≤ budget P n := by unfold budget; positivity
  linarith only [zle,zbound,s.base.high j,r.loc j,lo,high,hn,pos']

#print axioms large
#print axioms infinite
end Trace
end Bag
