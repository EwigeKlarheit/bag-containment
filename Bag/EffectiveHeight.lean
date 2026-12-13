import Bag.EffectiveCounter

namespace Bag.Effective
open Raw Reg Reg.Control Form Real
noncomputable section

/-- Fixed syntactic context around the explicit atom lists; the length
    of the left row list determines the extra unary-tagged tuples. -/
def markLeft (z : Syntax) : CQ (Marked.ar (I:=Col z.1)) :=
  (((Marked.link.join Marked.extra).join Marked.unary).join (Marked.tagged (lhs z))).close

def markRight (z : Syntax) : CQ (Marked.ar (I:=Col z.1)) :=
  ((((Marked.link.join Marked.extra).join Marked.square).join
    (Marked.extra.power z.2.1.length)).join (Marked.tagged (rhs z))).close

variable (b : Block) (n : ℕ)

theorem mark_left : markLeft (query b n) = Marked.left (inequality b n) := by
  unfold markLeft query
  rw [lhs_emit]
  rfl

theorem mark_right : markRight (query b n) = Marked.right (inequality b n) := by
  unfold markRight query
  rw [rhs_emit]
  simp only [Marked.right,inequality,emit,decode,List.length_replicate,copies,List.length_map]
  rfl

theorem mark_standard :
    (markLeft (query b n)).Standard ∧ (markRight (query b n)).Standard := by
  rw [mark_left,mark_right,inequality,decode_trim]
  have hp := Form.trim_nonempty (decode (dims b n) (encodeTerms b n))
  exact ⟨⟨Marked.safe_left _,Marked.positive_left _ hp,Marked.regular_left _,Marked.alpha_left _⟩,
    ⟨Marked.safe_right _,Marked.positive_right _ hp,Marked.regular_right _,Marked.alpha_right _⟩⟩

theorem gap_transfer {s : Sample} (x : Col (dims b n) → s.Var)
    (h : log 2 < evalList x (inequality b n).neg - evalList x (inequality b n).pos) :
    log 2 < evalList (x ∘ slot b) (compile (code b n) (beginAt b n)).neg -
      evalList (x ∘ slot b) (compile (code b n) (beginAt b n)).pos := by
  rw [← neg_sub,← score,← val_formula]
  rw [← neg_sub,← score,inequality,decode_trim] at h
  simpa only [score,Form.trim,zero_omit,value] using h

theorem amplified (e : Stops (code b n) (beginAt b n)) :
    ∃ (D : Type) (_ : Fintype D) (d : DB (Col (dims b n)) D), d.IsSet ∧
      2 * (inequality b n).right d < (inequality b n).left d := by
  obtain ⟨s,y,hy,bad⟩ := binary_failure _ _ e
  have inj : (y ∘ restore b) ∘ slot b (n:=n) = y := by
    funext a
    exact congrArg y (restore_slot b a)
  exact ⟨_,_,_,support_set (squared (y ∘ restore b)),amplify _ _ (hy.relabel _)
    (fun hc => bad (inj ▸ (good b _).mp hc))⟩

theorem mark_counterexample (e : Stops (code b n) (beginAt b n)) :
    ¬(markLeft (query b n)).SetInput (markRight (query b n)) := by
  rw [mark_left,mark_right]
  obtain ⟨D,t,d,hd,gap⟩ := amplified b n e
  obtain ⟨m,hm,h⟩ := (Marked.star_set_fail_iff (inequality b n) D).mpr ⟨d,hd,gap⟩
  exact fun law => not_lt_of_ge (law D m hm) h

theorem marked_lower (t : ℕ) (h : Long b n t)
    {D : Type} [Fintype D] (d : Input (Marked.ar (I:=Col (dims b n))) D)
    (bad : (markRight (query b n)).eval d < (markLeft (query b n)).eval d) :
    floorSize t < Fintype.card D := by
  rw [mark_left,mark_right] at bad
  obtain ⟨s,x,cap,gap⟩ := Marked.gap _ d bad
  obtain ⟨i,hi⟩ := lower_entropy _ _ _ t h (gap_transfer b n x gap)
  obtain ⟨u,hu⟩ := (Marked.star_bag_fail_iff (inequality b n) D).mp ⟨d,bad⟩
  obtain ⟨a,_⟩ := two_tags _ _ hu
  have pos : 0 < (Fintype.card D : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (Nonempty.intro a)
  have low : 0 < (floorSize t : ℝ) := by unfold floorSize; positivity
  exact_mod_cast (log_lt_log_iff low pos).mp (hi.trans_le (cap (slot b i)))

/-- For each proposed total computable domain bound there is a pure pair
    with a set counterexample, but not even a bag counterexample that fits. -/
theorem no_domain_bound (f : Syntax → ℕ) (hf : Computable f) :
    ∃ z, (markLeft z).Standard ∧ (markRight z).Standard ∧
      ¬(markLeft z).SetInput (markRight z) ∧
      ∀ (D : Type) [Fintype D] (d : Input (Marked.ar (I:=Col z.1)) D),
        (markRight z).eval d < (markLeft z).eval d → f z < Fintype.card D := by
  obtain ⟨c,hc⟩ := unbounded_clock
  obtain ⟨i,t,hs,ht,gt⟩ := hc _ (hf.comp ((pr_query c).comp pr_two).to_comp)
  exact ⟨_,(mark_standard c _).1,(mark_standard c _).2,mark_counterexample c _ hs,
    fun _ _ d bad => (gt.trans_le (below_floor t)).trans (marked_lower c _ t ht d bad)⟩

#print axioms mark_standard
#print axioms mark_counterexample
#print axioms marked_lower
#print axioms no_domain_bound
end
end Bag.Effective
