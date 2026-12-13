import Bag.Propagation

namespace Bag
variable {α : Type*} [SemilatticeSup α] [OrderBot α] [Info α]
variable {b : Frame α} {e : ℝ} {A B G : Arr α}
variable {i h l j : Ix} {Y Z V R : Ix → α}

theorem add_side (a b c f : α) :
    J a b c ≤ J a b (f ⊔ c) + J a f c := by
  rw [j_eq,j_eq,j_eq]
  have s := c_ant (a:=a) (show b ⊔ c ≤ b ⊔ (f ⊔ c) by incl)
  linarith only [s]

set_option maxHeartbeats 700000
/-- Equation (70). Both vertical labels in the same underlying square
    are adjoined and then removed with an explicit mutual information cost. -/
theorem transfer (m : Base b e) (g : Good b e G) (a : Good b e A) (v : Good b e B)
    (sq : Box G A B e)
    (y : LocalVar b e Y) (z : LocalVar b e Z) (r : LocalVar b e R)
    (cy : Carry G Y R e) (cz : Carry G Z Z e)
    (ih : i ≠ h) (il : i ≠ l) (ij : i ≠ j) (hl : h ≠ l) (hj : h ≠ j) (lj : l ≠ j) :
    J (Y h) (Z l) (A h l) - 500*e ≤ J (R i) (Z j) (B i j) := by
  have gh := g.edge ih
  have gl := g.edge lj.symm
  have ah := a.edge hl
  have vb := v.edge ij
  let f := G i h ⊔ (A h l ⊔ G j l)
  let w := G i h ⊔ G j l
  have lo := gl.reveal m (b.stash hj lj)
  have lo' := gh.adjoin m
    (c_collect (gl.outside ij.symm il.symm) (b.stash ih.symm il.symm)) lo
  have hi := h_collect (gh.high m) (gl.high m)
  have cost : I (b.x h ⊔ b.x l) w ≤ 20*e := by
    rw [i_sym,i_eq]; unfold w; linarith only [m.pos,lo',hi]
  have cut := i_cut (Y h) w (A h l)
  have ctrl := i_via (Y h ⊔ A h l) w (b.x h ⊔ b.x l)
  have inner : C (Y h ⊔ A h l) (b.x h ⊔ b.x l) ≤ e+e :=
    c_collect (c_push (y h)) ah.gen
  have first : J (Y h) (Z l) (A h l) ≤ J (Y h) (Z l) f + 22*e := by
    have t := add_side (Y h) (Z l) (A h l) w
    rw [show w ⊔ A h l = f by unfold w f; ac_rfl] at t
    linarith only [cut,ctrl,inner,cost,t]
  have yl : C (Y h) (R i ⊔ f) ≤ e := c_pad (cy ih) (by unfold f; incl)
  have zr : C (Z l) (Z j ⊔ f) ≤ e := c_pad (cz lj.symm) (by unfold f; incl)
  have mid := pass (Y h) (Z l) (R i) (Z j) f
  have hf : H f ≤ 3*b.D + 9*e := by
    unfold f; linarith only [h_collect (gh.high m) (h_collect (ah.high m) (gl.high m))]
  have lf : 2*b.D - 8*e ≤ C f (b.x i ⊔ b.x j) :=
    low₃mid m gh ah gl.rev hj (b.stash ih hj.symm) (b.stash il lj.symm)
  have via : C (B i j) f ≤ e := sq ih il ij hl hj lj
  have straight := j_small (b.x i ⊔ b.x j) f (B i j)
  have last := drop_side (R i) (Z j) (B i j) f (b.x i ⊔ b.x j)
  have endpoints : C (R i ⊔ Z j) (b.x i ⊔ b.x j) ≤ e+e :=
    c_collect (c_push (r i)) (c_push' (z j))
  linarith only [first,yl,zr,mid,hf,lf,via,straight,last,endpoints,vb.gen,vb.low m,m.pos]

#print axioms transfer

/-- The conditional, not merely unconditional, version of (73). -/
theorem discard (m : Base b e) {a y w s d z : α}
    (fe : I a (b.x h) ≤ e) (ly : C y (b.x h) ≤ e)
    (lw : C w (b.x h) ≤ e) (ld : C d (b.x h) ≤ e)
    (l72 : C s (y ⊔ w) ≤ e) (l73 : J w d y ≤ e)
    (dz : C z (d ⊔ a) ≤ e+e) :
    J s z a - 10*e ≤ J y z a := by
  have whole : I (d ⊔ (w ⊔ y)) a ≤ 4*e := by
    rw [i_sym] at fe
    linarith only [fe, i_via (d ⊔ (w ⊔ y)) a (b.x h), c_collect ld (c_collect lw ly)]
  have use73 : J w d (y ⊔ a) ≤ 5*e := by
    have h₁ := j_extra w d a y
    rw [j_sym a d (w ⊔ y), sup_comm a y] at h₁
    linarith only [h₁, l73, i_cut d a (w ⊔ y), whole]
  have rest := j_grow z w d (y ⊔ a)
  rw [j_chain, j_sym d w] at rest
  have erased := c_pad dz (show d ⊔ a ≤ d ⊔ (y ⊔ a) by incl)
  have extra := j_via s z (y ⊔ w) a
  rw [sup_comm y w, j_chain, j_sym w z] at extra
  rw [sup_comm y w] at l72
  linarith only [rest,use73,erased,jc z w (d ⊔ (y ⊔ a)),extra,l72,m.pos]

theorem double_info (m : Base b e) {a x r t z : α}
    (fe : I a (b.x i) ≤ e)
    (lr : C r (b.x i) ≤ e) (lt : C t (b.x i) ≤ e)
    (pr : C r x ≤ e) (pt : C t x ≤ e) (rt : I r t ≤ e) :
    J r z a + J t z a - 6*e ≤ J x z a := by
  have _ := m.pos
  have whole := i_via (r ⊔ t) a (b.x i)
  rw [i_sym] at fe
  have joint := j_extra r t a ⊥
  simp only [sup_bot_eq] at joint
  have red : J r t ⊥ = I r t := by canon; ring
  rw [red,j_sym a t] at joint
  have cond : J r t a ≤ 4*e := by
    have aux := i_cut t a r
    rw [sup_comm t r] at aux
    linarith only [whole,joint,rt,aux,c_collect lr lt,fe]
  have pp := add_side r z a t
  have more := j_via (r ⊔ t) z x a
  rw [j_chain] at more
  linarith only [pp,more,cond,c_collect pr pt]

structure Port (b : Frame α) (e : ℝ) (A B : Arr α)
    (Y Z S : Ix → α) (G : Arr α) (R : Ix → α) : Prop where
  gg : Good b e G
  sq : Box G A B e
  loc : LocalVar b e R
  send : Carry G Y R e
  fixed : Carry G Z Z e
  inc : ∀ i, C (R i) (S i) ≤ e

theorem step {G' : Arr α} {S S' R' : Ix → α} (m : Base b e)
    (a : Good b e A) (v : Good b e B)
    (y : LocalVar b e Y) (z : LocalVar b e Z)
    (p : Port b e A B Y Z S' G R) (q : Port b e A B Y Z S' G' R')
    (ind : ∀ i, I (R i) (R' i) ≤ e)
    (hl : h ≠ l)
    (chosen : J (S h) (Z l) (A h l) - 10*e ≤ J (Y h) (Z l) (A h l)) :
    ∃ i j, i ≠ j ∧ 2 * J (S h) (Z l) (A h l) - 10000*e ≤ J (S' i) (Z j) (B i j) := by
  obtain ⟨i,iv⟩ := freshIx [h,l] (by simp)
  obtain ⟨j,jv⟩ := freshIx [h,l,i] (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,← ne_eq] at iv jv
  obtain ⟨ih,il⟩ := iv
  obtain ⟨jh,jl,ji⟩ := jv
  have u := transfer m p.gg a v p.sq y z p.loc p.send p.fixed
    ih il ji.symm hl jh.symm jl.symm
  have w := transfer m q.gg a v q.sq y z q.loc q.send q.fixed
    ih il ji.symm hl jh.symm jl.symm
  have fin := double_info (z:=Z j) m (v.edge ji.symm).lfree (p.loc i) (q.loc i)
    (p.inc i) (q.inc i) (ind i)
  refine ⟨i,j,ji.symm,?_⟩
  linarith only [m.pos,chosen,u,w,fin]

#print axioms step

end Bag
