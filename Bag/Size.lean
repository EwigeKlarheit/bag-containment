import Bag.Amplify
import Bag.MarkBound

namespace Bag
open Real Form
noncomputable section
variable {σ : Type} [Fintype σ] (prog : σ → Ins σ) (s : σ)

theorem marked_set : (compile prog s).MarkSetInput ↔ ¬ Stops prog s := by
  constructor
  · intro law halt
    obtain ⟨d,x,b,bad⟩ := binary_failure prog s halt
    obtain ⟨m,hm,h⟩ := (compile prog s).mark_counter _ (support_set (squared x))
      (amplify x (compile prog s) b bad)
    exact not_lt_of_ge (law _ m hm) h
  exact fun h D _ m _ => (compile prog s).mark_sound ((iip prog s).mpr h) D m

theorem marked_bag : (compile prog s).MarkBag ↔ ¬ Stops prog s :=
  ⟨fun law => (marked_set prog s).mp (fun D _ m _ => law D m),
    fun h => (compile prog s).mark_sound ((iip prog s).mpr h)⟩

def floorSize (n : ℕ) : ℕ := 2 ^ (2 ^ (128*n) : ℕ)

theorem log_floorSize (n : ℕ) :
    log (floorSize n : ℝ) = (2:ℝ) ^ (128*n) * log 2 := by
  simp only [floorSize,Nat.cast_pow,Nat.cast_ofNat,log_pow]

theorem lower_entropy {d : Sample} (x : Letter (St σ) → d.Var)
    (n : ℕ) (h : ∀ k < n, (machine prog s).fires k)
    (gap : log 2 < evalList x (compile prog s).neg - evalList x (compile prog s).pos) :
    ∃ l, log (floorSize n : ℝ) < H (x l) := by
  let v := (letters (St σ)).map x
  let r := machine prog s
  rw [margin] at gap
  have start : r.pc 0 = s := rfl
  obtain ⟨i,hi⟩ := entropy_growth r d v n h
  rw [start] at hi
  have cost := (v.penalty (slow prog)).nonneg
  have pos : 0 ≤ budget (v.penalty (slow prog)).val (128*n) := by unfold budget; positivity
  have gt := mul_lt_mul_of_pos_left gap (show 0 < (2:ℝ)^(128*n) by positivity)
  rw [← log_floorSize] at gt
  exact ⟨Letter.X (r.pc n,0) i,gt.trans_le ((le_add_of_nonneg_right pos).trans hi)⟩

/-- Every finite bag counterexample to the marked query has more than
    2^(2^(128*n)) elements after any legal n-step prefix. -/
theorem lower_domain (n : ℕ) (h : ∀ k < n, (machine prog s).fires k)
    {D : Type} [Fintype D] (m : MarkDB (Letter (St σ)) D)
    (bad : (compile prog s).markRight m < (compile prog s).markLeft m) :
    floorSize n < Fintype.card D := by
  obtain ⟨d,x,cap,gap⟩ := (compile prog s).mark_gap m bad
  obtain ⟨i,hi⟩ := lower_entropy prog s x n h gap
  obtain ⟨t,_⟩ := (compile prog s).mark_extract m bad
  have positive : 0 < (Fintype.card D : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (Nonempty.intro t)
  have low : 0 < (floorSize n : ℝ) := by unfold floorSize; positivity
  exact_mod_cast (log_lt_log_iff low positive).mp (hi.trans_le (cap i))

#print axioms marked_bag
#print axioms marked_set
#print axioms lower_domain
end
end Bag
