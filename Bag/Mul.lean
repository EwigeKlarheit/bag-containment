import Bag.Path

namespace Bag

variable {α : Type*} [SemilatticeSup α] [OrderBot α] [Info α]
variable {b : Frame α} {e d : ℝ} {A B V : Arr α} {i j h k : Ix} {y : α}

structure Raw (b : Frame α) (e : ℝ) (A B : Arr α) (i j : Ix) (y : α) : Prop where
  low : b.D - 10*e ≤ H y
  gen : C y (b.x i ⊔ b.x j) ≤ 10*e
  path : ∀ {h}, i ≠ h → h ≠ j → C y (A i h ⊔ B h j) ≤ 40*e

theorem raw_exists [Extract α] (m : Base b e) (unit : Good b e b.E)
    (p : Good b e A) (q : Good b e B) (ij : i ≠ j) : ∃ y, Raw b e A B i j y := by
  obtain ⟨h,hv⟩ := freshIx [i,j] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hv
  obtain ⟨k,kv⟩ := freshIx [h,i,j] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at kv
  have a₀ := p.edge hv.1.symm
  have b₀ := q.edge hv.2
  have a₁ := p.edge kv.2.1.symm
  have b₁ := q.edge kv.2.2
  have ll := path_low m a₀ b₀ a₁ b₁ kv.1.symm
  have hh := high₂ m a₁ b₁
  have high := path_high m unit p q a₀.diff b₀.diff a₁.diff b₁.diff kv.1.symm
  let r := b.x i ⊔ b.x j
  let w := A i h ⊔ B h j
  let z := A i k ⊔ B k j
  obtain ⟨y,c0,c1,c2⟩ := Extract.make r w z
  rw [i_sym,i_eq] at c0
  rw [j_sym,j_eq,sup_comm w r] at c1
  rw [j_sym,j_eq] at c2
  have h0 : b.D - 10*e ≤ H y := by
    have hh' := c_ant (a:=z) (le_sup_left : r ≤ r ⊔ w)
    have lo := low₂ m a₁ b₁ ij
    change C z r ≤ _ at hh
    change _ ≤ H z at lo
    linarith only [lo,hh,hh',c0]
  have h1 : C y r ≤ 10*e := by
    change C z r ≤ _ at hh
    change _ ≤ C z (r ⊔ w) at ll
    linarith only [c1,hh,ll,m.pos]
  have h2 : C y w ≤ 10*e := by
    change C z w ≤ _ at high
    change _ ≤ C z (r ⊔ w) at ll
    linarith only [c2,high,ll]
  refine ⟨y,h0,h1,?_⟩
  intro l il lj
  by_cases hl : h = l
  · subst l; change C y w ≤ _
    linarith only [h2,m.pos]
  let v := A i l ⊔ B l j
  have tt := path_high m unit p q il lj a₀.diff b₀.diff (Ne.symm hl)
  have rr := path_low m (p.edge il) (q.edge lj) a₀ b₀ (Ne.symm hl)
  change C w v ≤ _ at tt
  change _ ≤ C w (r ⊔ v) at rr
  have step := prune₀ y w v r
  rw [j_sym,j_eq] at step
  change C y v ≤ _
  linarith only [step,h1,h2,tt,rr,m.pos]

theorem Raw.edge (raw : Raw b e A B i j y) (m : Base b e)
    (p : Good b e A) (q : Good b e B) (ij : i ≠ j) :
    Edge b (10000*e) i j y := by
  obtain ⟨h,hv⟩ := freshIx [i,j] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hv
  have a₀ := p.edge hv.1.symm
  have b₀ := q.edge hv.2
  let w := A i h ⊔ B h j
  have hy : C y w ≤ 40*e := raw.path hv.1.symm hv.2
  have wh : H w ≤ 2*b.D + 6*e := by
    unfold w; linarith only [h_collect (a₀.high m) (b₀.high m)]
  have fi : I w (b.x i) ≤ 20*e := by
    have lo := b₀.rev.adjoin m (c_collect (a₀.outside ij hv.2) (b.off ij))
      (a₀.rev.reveal m (b.off hv.1.symm))
    rw [sup_comm (B h j) (A i h)] at lo
    rw [i_eq]; unfold w at *
    linarith only [lo, wh, m.pos]
  have fj : I w (b.x j) ≤ 20*e := by
    have lo := a₀.adjoin m (c_collect (b₀.outside hv.1 ij.symm) (b.off ij.symm))
      (b₀.reveal m (b.off hv.2.symm))
    rw [i_eq]; unfold w at *
    linarith only [lo, wh, m.pos]
  have yin := i_via y (b.x i) w
  have yjn := i_via y (b.x j) w
  have ii : I y (b.x i) ≤ 60*e := by linarith only [yin,fi,hy]
  have jj : I y (b.x j) ≤ 60*e := by linarith only [yjn,fj,hy]
  have low := raw.low
  have gen := raw.gen
  refine ⟨ij, by linarith only [gen,m.pos], ?_, ?_, by linarith only [ii,m.pos],
    by linarith only [jj,m.pos]⟩
  · have hh := m.high i
    canon
    linarith only [subadd (b.x i) (b.x j),hh,low,gen,jj,m.pos]
  · have hh := m.high j
    canon
    linarith only [subadd (b.x i) (b.x j),hh,low,gen,ii,m.pos]

theorem raw_good (m : Base b e) (unit : Good b e b.E)
    (p : Good b e A) (q : Good b e B)
    (v : ∀ {i j}, i ≠ j → Raw b e A B i j (V i j)) :
    Good b (10000*e) V := by
  refine ⟨fun d => (v d).edge m p q d, ?_, ?_⟩
  · intro i j k ij ik jk
    obtain ⟨h,hv⟩ := freshIx [i,j,k] (by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,← ne_eq] at hv
    obtain ⟨hi,hj,hk⟩ := hv
    let u := b.x i ⊔ b.x j ⊔ b.x k
    have off : C u (b.out h) ≤ 0 :=
      c_le (sup_le (sup_le (b.apart hi.symm) (b.apart hj.symm)) (b.apart hk.symm))
    let f := A j h ⊔ B h k
    have hv1 : C (V i k) u ≤ 10*e := c_pad (v ik).gen (by unfold u; incl)
    have hv2 : C (V j k) u ≤ 10*e := c_pad (v jk).gen (by unfold u; incl)
    have hc : C (b.E i j) u ≤ e :=
      c_pad (unit.edge ij).gen (by unfold u; incl)
    have step : C (A i h) (b.E i j ⊔ f) ≤ e := c_pad (p.before ij hi.symm hj.symm)
      (by unfold f; incl)
    have trivial : C (B h k) (b.E i j ⊔ f) ≤ 0 := c_le (by unfold f; incl)
    have recov := c_hop ((v ik).path hi.symm hk) (c_collect step trivial)
    have bound := cut₂ m (p.edge hj.symm) (q.edge hk) (v jk).low hv2
      ((v jk).path hj.symm hk) off (c_collect hv1 hc) recov
    linarith only [bound,m.pos]
  · intro i j k ij ik jk
    obtain ⟨h,hv⟩ := freshIx [i,j,k] (by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,← ne_eq] at hv
    obtain ⟨hi,hj,hk⟩ := hv
    let u := b.x i ⊔ b.x j ⊔ b.x k
    have off : C u (b.out h) ≤ 0 :=
      c_le (sup_le (sup_le (b.apart hi.symm) (b.apart hj.symm)) (b.apart hk.symm))
    let f := A i h ⊔ B h j
    have hv1 : C (V i k) u ≤ 10*e := c_pad (v ik).gen (by unfold u; incl)
    have hv2 : C (V i j) u ≤ 10*e := c_pad (v ij).gen (by unfold u; incl)
    have hc : C (b.E j k) u ≤ e :=
      c_pad (unit.edge jk).gen (by unfold u; incl)
    have step : C (B h k) (b.E j k ⊔ f) ≤ e := c_pad (q.after hj hk jk)
      (by unfold f; incl)
    have trivial : C (A i h) (b.E j k ⊔ f) ≤ 0 := c_le (by unfold f; incl)
    have recov := c_hop ((v ik).path hi.symm hk) (c_collect trivial step)
    have bound := cut₂ m (p.edge hi.symm) (q.edge hj) (v ij).low hv2
      ((v ij).path hi.symm hj) off (c_collect hv1 hc) recov
    rw [sup_comm (V i j) (b.E j k)]
    linarith only [bound,m.pos]

def Two (A B V : Arr α) (e : ℝ) : Prop :=
  ∀ {i h j}, i ≠ h → i ≠ j → h ≠ j → C (V i j) (A i h ⊔ B h j) ≤ e

theorem Two.enlarge (p : Two A B V e) (le : e ≤ d) : Two A B V d :=
  fun h j k => (p h j k).trans le

/-- Lemma 20, including both coherence laws of the newly formed array. -/
theorem product_exists [Extract α] (m : Base b e) (unit : Good b e b.E)
    (p : Good b e A) (q : Good b e B) :
    ∃ V, Good b (10000*e) V ∧ Two A B V (10000*e) := by
  classical
  have rs : ∀ i j, ∃ y, i ≠ j → Raw b e A B i j y := by
    intro i j
    by_cases h : i = j
    · exact ⟨⊥, fun f => (f h).elim⟩
    · obtain ⟨y,r⟩ := raw_exists m unit p q h
      exact ⟨y, fun _ => r⟩
  choose V hv using rs
  refine ⟨V,raw_good m unit p q (fun h => hv _ _ h),?_⟩
  intro i h j ih ij hj
  linarith only [(hv i j ij).path ih hj,m.pos]

#print axioms product_exists

end Bag
