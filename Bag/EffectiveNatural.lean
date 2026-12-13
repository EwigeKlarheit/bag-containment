import Bag.EffectiveTemplates

namespace Bag.Effective
open Reg Reg.Control Form Finset
noncomputable section

variable (b : Block) {s : Sample} {n m : ℕ}

theorem cost_map (x : Glyph b n → s.Var) (j : Control b m → Control b n)
    (a : Control b m) (h : (code b m a).map j = code b n (j a)) :
    cost b (x ∘ relabel (Prod.map j id)) a = cost b x (j a) := by
  unfold cost
  apply sum_congr rfl
  intro t _
  unfold stateTerm
  rw [piece_map,step_map b j a t h]
  rfl

theorem chip_score (x : Glyph b n → s.Var) :
    score x (Expand.chip (letters (State b n)).toLabels) =
      (((letters (State b n)).map x).chip).val :=
  Expand.Agrees.start x (letters (State b n)).toLabels

private theorem singleton_sum (f : Fin (0+1) → ℝ) : (∑ i, f i) = f 0 := by
  rw [Fin.sum_univ_succ]
  simp

theorem val_stat (x : Col (dims b n) → s.Var) :
    value x (pack (addr b 0) (stat b)) =
      score (x ∘ slot b) (Expand.chip (letters (State b n)).toLabels) +
      (cost b (x ∘ slot b) (.inl 0) + ∑ i : Option b.L, cost b (x ∘ slot b) (.inr i)) := by
  rw [val_shift b x 0 (by omega : 0+0 ≤ n),stat,penalty_split,singleton_sum]
  let j := liftControl b 0 (by omega : 0+0 ≤ n)
  have e (a : Control b 0) :
      cost b ((x ∘ slot b) ∘ relabel (shift b 0 (by omega : 0+0 ≤ n))) a =
        cost b (x ∘ slot b) (j a) := cost_map b _ j a (const_part b a n)
  simp only [e,chip_score]
  rfl

theorem val_dyn (x : Col (dims b n) → s.Var) (i : Fin n) :
    value x (pack (addr b i.val) (dyn b)) = cost b (x ∘ slot b) (.inl i.succ) := by
  rw [val_shift b x i.val (by omega : i.val+1 ≤ n),dyn,score_sum]
  exact cost_map b (x ∘ slot b) (liftControl b i.val (by omega : i.val+1 ≤ n)) (.inl 1)
    (dynamic_part b i)

theorem val_penalty (x : Col (dims b n) → s.Var) :
    value x (penaltyCode b n) =
      score (x ∘ slot b) (Expand.penalty (letters _) (slow (code b n))) := by
  rw [penaltyCode,val_plus,val_total,val_stat,penalty_split,Fin.sum_univ_succ]
  simp only [val_dyn]
  ac_rfl

theorem val_signal (x : Col (dims b n) → s.Var) :
    value x (pack (addr b n) (sig b)) =
    score (x ∘ slot b) (Expand.signal (letters (State b n)) (beginAt b n,0)) := by
  rw [val_shift b x n (by omega : n+0 ≤ n),sig,Expand.Agrees.signal_ok,Expand.Agrees.signal_ok]
  rfl

theorem val_formula (x : Col (dims b n) → s.Var) :
    value x (encodeTerms b n) = score (x ∘ slot b) (compile (code b n) (beginAt b n)) := by
  rw [encodeTerms,val_plus,val_scale,val_swap,val_penalty,val_signal]
  have t (F : Form (Glyph b n)) : score (x ∘ slot b) F.trim = score (x ∘ slot b) F := by
    simp only [score,Form.trim,zero_omit]
  rw [compile,t,score_add,score_times,score_neg]

def inequality (n : ℕ) := decode (dims b n) (trim (encodeTerms b n))

theorem good (x : Col (dims b n) → s.Var) :
    (inequality b n).Good x ↔ (compile (code b n) (beginAt b n)).Good (x ∘ slot b) := by
  rw [inequality,decode_trim,trim_iff,good_iff,good_iff,← val_formula]
  rfl

theorem sound (n : ℕ) (h : ¬ Stops (code b n) (beginAt b n)) : (inequality b n).Bag :=
  (inequality b n).sound (fun d x => (good b x).mpr ((iip _ _).mpr h d _))

theorem complete (n : ℕ) (h : (inequality b n).SetInput) : ¬ Stops (code b n) (beginAt b n) := by
  intro e
  obtain ⟨d,y,hy,bad⟩ := binary_failure _ _ e
  have inj : (y ∘ restore b) ∘ slot b (n:=n) = y := by
    funext a
    exact congrArg y (restore_slot b a)
  exact (inequality b n).counter (y ∘ restore b) (hy.relabel _).uniform
    (fun hc => bad (inj ▸ (good b _).mp hc)) h

#print axioms val_formula
#print axioms sound
#print axioms complete
end
end Bag.Effective

