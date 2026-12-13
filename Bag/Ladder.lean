import Bag.Geometry

namespace Bag
variable {α : Type*} [SemilatticeSup α] [OrderBot α] [Info α]
variable {b : Frame α} {e : ℝ} {A B V G P : Arr α}
set_option maxHeartbeats 1800000

def four (b : Frame α) (i h l j : Ix) := b.x i ⊔ (b.x h ⊔ (b.x l ⊔ b.x j))
theorem off₄ {i h l j x : Ix} (b : Frame α) (xi : x ≠ i) (xh : x ≠ h)
    (xl : x ≠ l) (xj : x ≠ j) :
    C (four b i h l j) (b.out x) ≤ 0 :=
  c_le (sup_le (b.apart xi.symm) (sup_le (b.apart xh.symm)
    (sup_le (b.apart xl.symm) (b.apart xj.symm))))

theorem prune_box {i h l j : Ix} {f : α} {n : ℝ}
    (m : Base b e) (g : Good b e G) (v : Good b e V) (p : Good b e P)
    (ih : i ≠ h) (il : i ≠ l) (ij : i ≠ j) (hl : h ≠ l) (hj : h ≠ j) (lj : l ≠ j)
    (hf : H f ≤ (n+3)*b.D + 30*e)
    (lf : n*b.D-50*e ≤ C f (four b i h l j))
    (h₀ : G i h ≤ f) (h₁ : G j l ≤ f)
    (hs : C (V h l) f ≤ e) (hy : C (P i j) f ≤ 4*e) :
    C (P i j) (G i h ⊔ (V h l ⊔ G j l)) ≤ 1000*e := by
  let u := four b i h l j
  have a := g.edge ih
  have z := (g.edge lj.symm).rev
  have d := v.edge hl
  have lo := low₃ m a d z il ij hj
  have ua : C (G i h) u ≤ e := c_pad a.gen (by unfold u four; incl)
  have uz : C (G j l) u ≤ e := c_pad z.gen (by unfold u four; incl)
  have ud : C (V h l) u ≤ e := c_pad d.gen (by unfold u four; incl)
  have uy : C (P i j) u ≤ e := c_pad (p.edge ij).gen (by unfold u four; incl)
  have cut := shortcut₀ hf lf lo (c_collect ua (c_collect ud uz))
    (c_collect (c_le h₀) (c_collect hs (c_le h₁))) uy hy
  linarith only [cut,m.pos]

/-- Two adjacent squares, then remove the interior rung and vertex. -/
theorem ladder₂ (m : Base b e) (g : Good b e G) (a : Good b e A)
    (v : Good b e V) (p : Good b e P)
    (sq : Box G A B e) (bottom : Two A A V e) (top : Two B B P e) :
    Box G V P (1000*e) := by
  intro i h l j ih il ij hl hj lj
  obtain ⟨x,xn⟩ := freshIx [i,h,l,j] (by simp)
  obtain ⟨y,yn⟩ := freshIx [i,h,l,j,x] (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,← ne_eq] at xn yn
  obtain ⟨xi,xh,xl,xj⟩ := xn
  obtain ⟨yi,yh,yl,yj,yx⟩ := yn
  let u := four b i h l j
  let f := (G y x ⊔ A h x) ⊔ (G i h ⊔ (A x l ⊔ G j l))
  have ex := a.edge xh.symm
  have ey := g.edge yx
  have hf : H f ≤ ((2:ℝ)+3)*b.D+30*e := by
    unfold f
    linarith only [m.pos, h_collect (h_collect (ey.high m) (ex.high m))
      (h_collect ((g.edge ih).high m)
      (h_collect ((a.edge xl).high m) ((g.edge lj.symm).high m)))]
  have lx := ex.rev.reveal m (off₄ b xi xh xl xj)
  have ly := ey.adjoin m (c_collect (ex.outside yh.symm yx.symm) (off₄ b yi yh yl yj)) lx
  have low : 2*b.D-50*e ≤ C f u := by
    have part := ly.trans (c_mono (le_sup_left : G y x ⊔ A h x ≤ f))
    unfold u
    linarith only [part,m.pos]
  have hs : C (V h l) f ≤ e := c_pad (bottom xh.symm hl xl) (by unfold f; incl)
  have r₁ : C (B i y) f ≤ e :=
    c_pad (sq ih xi.symm yi.symm xh.symm yh.symm yx.symm) (by unfold f; incl)
  have r₂ : C (B y j) f ≤ e :=
    c_pad (sq yx yl yj xl xj lj) (by unfold f; incl)
  have hy : C (P i j) f ≤ 4*e := by
    linarith only [m.pos,c_hop (top yi.symm ij yj) (c_collect r₁ r₂)]
  exact prune_box m g v p ih il ij hl hj lj hf low
    (by unfold f; incl) (by unfold f; incl) hs hy

/-- The three-square version. The lower bound on the entropy remaining
    in the tree uses the two interior rungs and two lower edges. -/
theorem ladder₃ (m : Base b e) (g : Good b e G) (a : Good b e A)
    (v : Good b e V) (p : Good b e P)
    (sq : Box G A B e) (bottom : Cube A V e) (top : Cube B P e) :
    Box G V P (1000*e) := by
  intro i h l j ih il ij hl hj lj
  obtain ⟨x,xn⟩ := freshIx [i,h,l,j] (by simp)
  obtain ⟨y,yn⟩ := freshIx [i,h,l,j,x] (by simp)
  obtain ⟨w,wn⟩ := freshIx [i,h,l,j,x,y] (by simp)
  obtain ⟨z,zn⟩ := freshIx [i,h,l,j,x,y,w] (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,← ne_eq] at xn yn wn zn
  obtain ⟨xi,xh,xl,xj⟩ := xn
  obtain ⟨yi,yh,yl,yj,yx⟩ := yn
  obtain ⟨wi,wh,wl,wj,wx,wy⟩ := wn
  obtain ⟨zi,zh,zl,zj,zx,zy,zw⟩ := zn
  let u := four b i h l j
  let f := (G z w ⊔ (G y x ⊔ (A x w ⊔ A h x))) ⊔ (G i h ⊔ (A w l ⊔ G j l))
  have ex := a.edge xh.symm
  have ey := g.edge yx
  have ew := a.edge wx.symm
  have ez := g.edge zw
  have hf : H f ≤ ((4:ℝ)+3)*b.D+30*e := by
    unfold f
    linarith only [m.pos, h_collect
      (h_collect (ez.high m) (h_collect (ey.high m) (h_collect (ew.high m) (ex.high m))))
      (h_collect ((g.edge ih).high m)
      (h_collect ((a.edge wl).high m) ((g.edge lj.symm).high m)))]
  have lx := ex.rev.reveal m (off₄ b xi xh xl xj)
  have lw := ew.rev.adjoin m
    (c_collect (ex.outside wh.symm wx.symm) (off₄ b wi wh wl wj)) lx
  have ly := ey.adjoin m (c_collect
    (c_collect (ew.outside yx.symm wy) (ex.outside yh.symm yx.symm)) (off₄ b yi yh yl yj)) lw
  have lz := ez.adjoin m (c_collect
    (c_collect (ey.outside zy.symm zx.symm)
      (c_collect (ew.outside zx.symm zw.symm) (ex.outside zh.symm zx.symm)))
    (off₄ b zi zh zl zj)) ly
  have low : 4*b.D-50*e ≤ C f u := by
    have part := lz.trans (c_mono (le_sup_left :
      G z w ⊔ (G y x ⊔ (A x w ⊔ A h x)) ≤ f))
    unfold u
    linarith only [part,m.pos]
  have hs : C (V h l) f ≤ e :=
    c_pad (bottom xh.symm wh.symm hl wx.symm xl wl) (by unfold f; incl)
  have r₁ : C (B i y) f ≤ e :=
    c_pad (sq ih xi.symm yi.symm xh.symm yh.symm yx.symm) (by unfold f; incl)
  have r₂ : C (B y z) f ≤ e :=
    c_pad (sq yx wy.symm zy.symm wx.symm zx.symm zw.symm) (by unfold f; incl)
  have r₃ : C (B z j) f ≤ e :=
    c_pad (sq zw zl zj wl wj lj) (by unfold f; incl)
  have hy : C (P i j) f ≤ 4*e := by
    linarith only [c_hop (top yi.symm zi.symm ij zy.symm yj zj)
      (c_collect r₁ (c_collect r₂ r₃))]
  exact prune_box m g v p ih il ij hl hj lj hf low
    (by unfold f; incl) (by unfold f; incl) hs hy

#print axioms ladder₃

end Bag
