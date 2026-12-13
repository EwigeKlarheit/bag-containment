import Bag.Geometry

namespace Bag
variable {α : Type*} [SemilatticeSup α] [OrderBot α] [Info α]
variable {b : Frame α} {e : ℝ} {A B V G P : Arr α}
set_option maxHeartbeats 1600000

/-- A six-edge computation gives the same output, to controlled accuracy,
    after regrouping as two triples or three pairs. -/
theorem exchange (m : Base b e) (p : Good b e A) (v : Good b e V)
    (q : Good b e B) (aa : Two A A B e) (ap : Cube A P e) (pp : Two P P V e) :
    Cube B V (1000*e) := by
  intro i h l j ih il ij hl hj lj
  obtain ⟨x,xn⟩ := freshIx [i,h,l,j] (by simp)
  obtain ⟨y,yn⟩ := freshIx [i,h,l,j,x] (by simp)
  obtain ⟨z,zn⟩ := freshIx [i,h,l,j,x,y] (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,← ne_eq] at xn yn zn
  obtain ⟨xi,xh,xl,xj⟩ := xn
  obtain ⟨yi,yh,yl,yj,yx⟩ := yn
  obtain ⟨zi,zh,zl,zj,zx,zy⟩ := zn
  let u := b.x i ⊔ (b.x h ⊔ (b.x l ⊔ b.x j))
  let f := (A i x ⊔ (A h y ⊔ A l z)) ⊔ (A x h ⊔ (A y l ⊔ A z j))
  let s := B i h ⊔ (B h l ⊔ B l j)
  have ex := p.edge xi.symm
  have ey := p.edge yh.symm
  have ez := p.edge zl.symm
  have hf : H f ≤ 6*b.D + 18*e := by
    unfold f
    linarith only [h_collect (h_collect (ex.high m) (h_collect (ey.high m) (ez.high m)))
      (h_collect ((p.edge xh).high m) (h_collect ((p.edge yl).high m) ((p.edge zj).high m)))]
  have off {k : Ix} (ki : k ≠ i) (kh : k ≠ h) (kl : k ≠ l) (kj : k ≠ j) :
      C u (b.out k) ≤ 0 := c_le (sup_le (b.apart ki.symm) (sup_le (b.apart kh.symm)
        (sup_le (b.apart kl.symm) (b.apart kj.symm))))
  have lz := ez.rev.reveal m (off zi zh zl zj)
  have ly := ey.rev.adjoin m (c_collect (ez.outside yl.symm zy)
    (off yi yh yl yj)) lz
  have lx := ex.rev.adjoin m (c_collect
    (c_collect (ey.outside xh.symm yx) (ez.outside xl.symm zx)) (off xi xh xl xj)) ly
  have low := lx.trans (c_mono (le_sup_left :
    A i x ⊔ (A h y ⊔ A l z) ≤ f))
  have lv := low₃ m (q.edge ih) (q.edge hl) (q.edge lj) il ij hj
  have hs : C s u ≤ 3*e := by
    have a : C (B i h) u ≤ e := c_pad (q.edge ih).gen (by unfold u; incl)
    have c : C (B h l) u ≤ e := c_pad (q.edge hl).gen (by unfold u; incl)
    have d : C (B l j) u ≤ e := c_pad (q.edge lj).gen (by unfold u; incl)
    unfold s; linarith only [c_collect a (c_collect c d)]
  have fs : C s f ≤ 3*e := by
    have a : C (B i h) f ≤ e := c_pad (aa xi.symm ih xh) (by unfold f; incl)
    have c : C (B h l) f ≤ e := c_pad (aa yh.symm hl yl) (by unfold f; incl)
    have d : C (B l j) f ≤ e := c_pad (aa zl.symm lj zj) (by unfold f; incl)
    unfold s; linarith only [c_collect a (c_collect c d)]
  have last : C (V i j) u ≤ e := c_pad (v.edge ij).gen (by unfold u; incl)
  have a : C (P i y) f ≤ e :=
    c_pad (ap xi.symm ih yi.symm xh yx.symm yh.symm) (by unfold f; incl)
  have d : C (P y j) f ≤ e :=
    c_pad (ap yl zy.symm yj zl.symm lj zj) (by unfold f; incl)
  have recov := c_hop (pp yi.symm ij yj) (c_collect a d)
  have final := shortcut₀ hf low lv hs fs last recov
  change C (V i j) s ≤ _
  linarith only [final,m.pos]

end Bag
