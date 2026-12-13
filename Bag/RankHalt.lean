import Bag.Levels

namespace Bag
variable {σ : Type*} {prog : σ → Ins σ} (r : Run prog)
def Run.delayed : Run (slow prog) :=
  ⟨r.pw,fun t => r.u (ticks t),fun t => r.v (ticks t),r.u0,r.v0⟩

namespace Rank

theorem choose_width (h : ℕ) (N : ℝ) (nonneg : 0 ≤ N) :
    ∃ l : ℕ, N*(960*budget h l) < ((l+1:ℕ):ℝ)*((l+1:ℕ):ℝ) := by
  obtain ⟨l,hl⟩ := exists_nat_gt (2*960*N*(h:ℝ))
  refine ⟨l,?_⟩
  have a := mul_lt_mul_of_pos_right hl (show (0:ℝ)<l+1 by positivity)
  have p : 0 ≤ N*(h:ℝ) := by positivity
  unfold budget
  push_cast
  linarith only [a,p,show (0:ℝ) ≤ (l:ℝ) by positivity]

variable [Fintype σ]

theorem finite_model (K : Type*) [DivisionRing K] (n : ℕ)
    (h : ∀ t < n, r.fires t) (stop : prog (r.pc n) = .halt) (N : ℝ) (nonneg : 0 ≤ N) :
    ∃ (Ω : Type) (_ : Fintype Ω) (v : Values σ (Space K Ω)),
      N * (v.penalty prog).val < v.signal (r.pc 0) := by
  let d := 1+2*(2^n)
  have odd : Nat.Coprime 2 d :=
    (Nat.coprime_add_mul_left_right ..).mpr (Nat.coprime_one_right _)
  have size : 2^n ≤ d := by unfold d; omega
  letI : NeZero d := ⟨by unfold d; omega⟩
  obtain ⟨l,gap⟩ := choose_width d N nonneg
  obtain ⟨m,mpos,cop,wide,fits⟩ := modulus r n (l+1)
  letI : NeZero m := ⟨by omega⟩
  let orbit' := orbit r cop odd size fits
  have left : startSet m d (l+1) ⊆ (clock cop odd (l+1)).Z := start_le
  obtain ⟨v,cost,gain⟩ := orbit'.realized h stop K (clock_ok cop odd wide) left
    (first_layer r (m:=m) (h:=d) (L:=l+1))
  rw [start_size wide,Nat.cast_mul] at gain
  exact ⟨Coord m d,inferInstance,v,lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left cost nonneg) (gap.trans_le gain)⟩

/-- The converse to Bag.universal. No assumptions about a combinatorial
    model are left. In fact no finite multiplier N can work if the run halts. -/
theorem halts (K : Type*) [DivisionRing K] (n : ℕ)
    (h : ∀ t < n, r.fires t) (stop : prog (r.pc n) = .halt) (N : ℝ) (nonneg : 0 ≤ N) :
    ∃ (Ω : Type) (_ : Fintype Ω) (v : Values (St σ) (Space K Ω)),
      N * (v.penalty (slow prog)).val < v.signal (r.pc 0,0) :=
  finite_model r.delayed K (128*n) (r.delay n h) (r.halted n stop) N nonneg

theorem counterexample (K : Type*) [DivisionRing K] (n : ℕ)
    (h : ∀ t < n, r.fires t) (stop : prog (r.pc n) = .halt) :
    ∃ (Ω : Type) (_ : Fintype Ω) (v : Values (St σ) (Space K Ω)),
      10^30 * (v.penalty (slow prog)).val < v.signal (r.pc 0,0) :=
  halts r K n h stop _ (by norm_num)

#print axioms halts
#print axioms counterexample
end Rank
end Bag
