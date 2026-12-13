import Bag.Core

namespace Bag

abbrev Ix := Fin 8
abbrev Arr (α : Type*) := Ix → Ix → α

variable {α : Type*} [SemilatticeSup α] [OrderBot α] [Info α]

/-- out i contains every basis variable except i. -/
structure Frame (α : Type*) [SemilatticeSup α] [OrderBot α] [Info α] where
  x : Ix → α
  out : Ix → α
  D : ℝ
  E : Arr α
  sym : ∀ i j, E i j = E j i
  apart : ∀ {i j}, i ≠ j → x i ≤ out j

structure Base (b : Frame α) (e : ℝ) : Prop where
  pos : 0 ≤ e
  low : ∀ i, b.D - e ≤ H (b.x i)
  high : ∀ i, H (b.x i) ≤ b.D + e
  free : ∀ i, I (b.x i) (b.out i) ≤ e

structure Edge (b : Frame α) (e : ℝ) (i j : Ix) (a : α) : Prop where
  diff : i ≠ j
  gen : C a (b.x i ⊔ b.x j) ≤ e
  left : C (b.x i) (a ⊔ b.x j) ≤ e
  right : C (b.x j) (a ⊔ b.x i) ≤ e
  lfree : I a (b.x i) ≤ e
  rfree : I a (b.x j) ≤ e

structure Good (b : Frame α) (e : ℝ) (A : Arr α) : Prop where
  edge : ∀ {i j}, i ≠ j → Edge b e i j (A i j)
  before : ∀ {i j k}, i ≠ j → i ≠ k → j ≠ k → C (A i k) (b.E i j ⊔ A j k) ≤ e
  after : ∀ {i j k}, i ≠ j → i ≠ k → j ≠ k → C (A i k) (A i j ⊔ b.E j k) ≤ e

variable {b : Frame α} {e d : ℝ} {a r u s : α} {A : Arr α} {i j k : Ix}

theorem Base.enlarge (p : Base b e) (le : e ≤ d) : Base b d := by
  refine ⟨p.pos.trans le, ?_, ?_, fun i => (p.free i).trans le⟩
  · intro i; linarith only [le,p.low i]
  · intro i; linarith only [le,p.high i]

theorem Edge.enlarge (p : Edge b e i j a) (le : e ≤ d) : Edge b d i j a :=
  ⟨p.diff,p.gen.trans le,p.left.trans le,p.right.trans le,p.lfree.trans le,p.rfree.trans le⟩

theorem Good.enlarge (p : Good b e A) (le : e ≤ d) : Good b d A :=
  ⟨fun h => (p.edge h).enlarge le,fun h k l => (p.before h k l).trans le,
    fun h k l => (p.after h k l).trans le⟩

theorem Edge.rev (p : Edge b e i j a) : Edge b e j i a :=
  ⟨Ne.symm p.diff, by rw [sup_comm]; exact p.gen,p.right,p.left,p.rfree,p.lfree⟩

theorem Edge.cost (p : Edge b e i j a) (li : b.x i ≤ u) (lj : b.x j ≤ u) :
    C a u ≤ e := c_pad p.gen (sup_le li lj)

theorem Edge.outside (p : Edge b e i j a) (hi : i ≠ k) (hj : j ≠ k) :
    C a (b.out k) ≤ e := p.cost (b.apart hi) (b.apart hj)

theorem Edge.high (p : Edge b e i j a) (m : Base b e) : H a ≤ b.D + 3 * e := by
  have t := p.lfree
  rw [i_eq] at t
  have l := p.gen
  rw [sup_comm] at l
  linarith only [t,c_via a (b.x j) (b.x i),l,che (b.x j) (b.x i),m.high j]

theorem Edge.full (p : Edge b e i j a) (m : Base b e) :
    b.D - 3*e ≤ C a (b.out i) := by
  have f := m.free i
  rw [i_eq] at f
  have t := c_pad p.left (sup_le_sup le_rfl (b.apart p.diff.symm) :
    a ⊔ b.x j ≤ a ⊔ b.out i)
  linarith only [m.low i,f,t,c_via (b.x i) a (b.out i)]

theorem Edge.low (p : Edge b e i j a) (m : Base b e) :
    b.D - 3*e ≤ H a := (p.full m).trans (che ..)

theorem Edge.fresh (p : Edge b e i j a) (m : Base b e) :
    I a (b.out i) ≤ 6*e := by rw [i_eq]; linarith only [p.high m,p.full m]

theorem Edge.reveal (p : Edge b e i j a) (m : Base b e) (hu : C u (b.out i) ≤ d) :
    b.D - 3*e - d ≤ C a u := by
  have h := i_more a u (b.out i)
  rw [i_eq,i_eq] at h
  linarith only [h,p.full m,hu]

theorem Edge.adjoin {w : ℝ} (p : Edge b e i j a) (m : Base b e)
    (hu : C (r ⊔ u) (b.out i) ≤ d) (hr : w ≤ C r u) :
    w + (b.D - 3*e - d) ≤ C (a ⊔ r) u := by
  rw [c_add]; exact add_le_add hr (p.reveal m hu)

theorem Edge.adjoinH {w : ℝ} (p : Edge b e i j a) (m : Base b e)
    (hu : C r (b.out i) ≤ d) (hr : w ≤ H r) :
    w + (b.D - 3*e - d) ≤ H (a ⊔ r) := by
  rw [h_eq]; exact add_le_add hr (p.reveal m hu)

theorem Frame.off (b : Frame α) {i j} (h : i ≠ j) : C (b.x i) (b.out j) ≤ 0 :=
  c_le (b.apart h)

theorem Frame.stash (b : Frame α) {i j k} (p : i ≠ k) (q : j ≠ k) :
    C (b.x i ⊔ b.x j) (b.out k) ≤ 0 :=
  c_le (sup_le (b.apart p) (b.apart q))

end Bag
