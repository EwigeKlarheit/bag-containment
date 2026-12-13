import Bag.Geometry

namespace Bag
variable {α : Type*} [SemilatticeSup α] [OrderBot α] [Info α]
variable {b : Frame α} {e : ℝ} {A B : Arr α} {Y Z U W : Ix → α}

/-- Decoding with a common label tuple. -/
theorem funnel {x y z f : α} {s t : ℝ} (a : C x (y ⊔ f) ≤ s)
    (b : C y (z ⊔ f) ≤ t) : C x (z ⊔ f) ≤ s+t := by
  have p := c_via x y (z ⊔ f)
  have q := c_pad a (show y ⊔ f ≤ y ⊔ (z ⊔ f) by incl)
  linarith only [p,q,b]

theorem carry₂ (m : Base b e) (p : Good b e A) (q : Good b e B)
    (pow : Two A A B e) (hy : LocalVar b e Y) (hz : LocalVar b e Z)
    (a : Carry A Y U e) (c : Carry A U Z e) : Carry B Y Z (1000*e) := by
  intro i j ij
  obtain ⟨h,nh⟩ := freshIx [i,j] (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,← ne_eq] at nh
  obtain ⟨hi,hj⟩ := nh
  let f := A i h ⊔ A h j
  have t₁ : C (Y j) (U h ⊔ f) ≤ e := c_pad (a hj) (by unfold f; incl)
  have t₂ : C (U h) (Z i ⊔ f) ≤ e := c_pad (c hi.symm) (by unfold f; incl)
  have t₃ : C (Y j ⊔ Z i) (b.x i ⊔ b.x j) ≤ e+e :=
    c_collect (c_push' (hy j)) (c_push (hz i))
  have r := q.edge ij
  have cut := cut₂ m (p.edge hi.symm) (p.edge hj) (r.low m) r.gen
    (pow hi.symm ij hj) (b.stash hi.symm hj.symm) t₃ (funnel t₁ t₂)
  linarith only [cut,m.pos]

theorem carry₃ (m : Base b e) (p : Good b e A) (q : Good b e B)
    (pow : Cube A B e) (hy : LocalVar b e Y) (hz : LocalVar b e Z)
    (a : Carry A Y U e) (c : Carry A U W e) (d : Carry A W Z e) :
    Carry B Y Z (1000*e) := by
  intro i j ij
  obtain ⟨h,nh⟩ := freshIx [i,j] (by simp)
  obtain ⟨l,nl⟩ := freshIx [i,j,h] (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,← ne_eq] at nh nl
  obtain ⟨hi,hj⟩ := nh
  obtain ⟨li,lj,lh⟩ := nl
  let f := A i h ⊔ (A h l ⊔ A l j)
  have t₁ : C (Y j) (U l ⊔ f) ≤ e := c_pad (a lj) (by unfold f; incl)
  have t₂ : C (U l) (W h ⊔ f) ≤ e := c_pad (c lh.symm) (by unfold f; incl)
  have t₃ : C (W h) (Z i ⊔ f) ≤ e := c_pad (d hi.symm) (by unfold f; incl)
  have t₄ : C (Y j ⊔ Z i) (b.x i ⊔ b.x j) ≤ e+e :=
    c_collect (c_push' (hy j)) (c_push (hz i))
  have r := q.edge ij
  have a₀ := p.edge hi.symm
  have a₁ := p.edge lh.symm
  have a₂ := p.edge lj
  have hf := h_collect (a₀.high m) (h_collect (a₁.high m) (a₂.high m))
  have low := low₃mid m a₀ a₁ a₂ hj (b.stash hi.symm hj.symm) (b.stash li.symm lj.symm)
  have cut := shortcut hf low (r.low m) r.gen (pow hi.symm li.symm ij lh.symm hj lj) t₄
    (funnel t₁ (funnel t₂ t₃))
  linarith only [cut,m.pos]

end Bag
