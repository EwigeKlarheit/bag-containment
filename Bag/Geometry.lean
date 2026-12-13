import Bag.Mul

namespace Bag
variable {α : Type*} [SemilatticeSup α] [OrderBot α] [Info α]
variable {b : Frame α} {e d : ℝ} {a r u s f g w : α} {A B V G : Arr α}
variable {i j h k l : Ix}

def Cube (A B : Arr α) (e : ℝ) : Prop :=
  ∀ {i h l j}, i ≠ h → i ≠ l → i ≠ j → h ≠ l → h ≠ j → l ≠ j →
    C (B i j) (A i h ⊔ (A h l ⊔ A l j)) ≤ e

def Box (G A B : Arr α) (e : ℝ) : Prop :=
  ∀ {i h l j}, i ≠ h → i ≠ l → i ≠ j → h ≠ l → h ≠ j → l ≠ j →
    C (B i j) (G i h ⊔ (A h l ⊔ G j l)) ≤ e

def Carry (A : Arr α) (Y Z : Ix → α) (e : ℝ) : Prop :=
  ∀ {i j}, i ≠ j → C (Y j) (Z i ⊔ A i j) ≤ e

def LocalVar (b : Frame α) (e : ℝ) (Y : Ix → α) : Prop :=
  ∀ i, C (Y i) (b.x i) ≤ e

variable {Y Z : Ix → α}

theorem LocalVar.enlarge (p : LocalVar b e Y) (le : e ≤ d) : LocalVar b d Y :=
  fun i => (p i).trans le

theorem Carry.enlarge (p : Carry A Y Z e) (le : e ≤ d) : Carry A Y Z d :=
  fun ij => (p ij).trans le

theorem Cube.enlarge (p : Cube A B e) (le : e ≤ d) : Cube A B d :=
  fun ih il ij hl hj lj => (p ih il ij hl hj lj).trans le
theorem Box.enlarge (p : Box G A B e) (le : e ≤ d) : Box G A B d :=
  fun ih il ij hl hj lj => (p ih il ij hl hj lj).trans le

theorem adjoinLow {t : ℝ} (p : Edge b e i j a) (m : Base b e)
    (off : C (r ⊔ u) (b.out i) ≤ d) (low : t ≤ C r u) (inc : a ⊔ r ≤ s) :
    t + (b.D - 3*e - d) ≤ C s u := (p.adjoin m off low).trans (c_mono inc)

theorem low₃ (m : Base b e) (p : Edge b e i h a) (q : Edge b e h l r)
    (t : Edge b e l j s) (il : i ≠ l) (ij : i ≠ j) (hj : h ≠ j) :
    3*b.D - 12*e ≤ H (a ⊔ (r ⊔ s)) := by
  have step := p.adjoinH m
    (c_collect (q.outside p.diff.symm il.symm) (t.outside il.symm ij.symm)) (low₂ m q t hj)
  linarith only [step]

theorem low₃mid (m : Base b e) (p : Edge b e i h a) (q : Edge b e h l r)
    (t : Edge b e l j s) (hj : h ≠ j)
    (x : C u (b.out h) ≤ 0) (y : C u (b.out l) ≤ 0) :
    2*b.D - 8*e ≤ C (a ⊔ (r ⊔ s)) u := by
  have lo := t.reveal m y
  have off := c_collect (t.outside q.diff.symm hj.symm) x
  have step := p.rev.adjoin m off lo
  have sub := c_mono (c:=u) (show a ⊔ s ≤ a ⊔ (r ⊔ s) by incl)
  linarith only [m.pos,step,sub]

theorem two_cube (p : Two A A V e) (q : Two A V B e) :
    Cube A B (2*e) := by
  intro i h l j ih il ij hl hj lj
  have key : C (A i h ⊔ V h j) (A i h ⊔ (A h l ⊔ A l j)) ≤ 0 + e :=
    c_collect (c_le le_sup_left) (c_push' (p hl hj lj))
  linarith only [c_hop (q ih ij hj) key]

theorem cube_exists [Extract α] (m : Base b e) (unit : Good b e b.E)
    (p : Good b e A) :
    ∃ B, Good b (10^9*e) B ∧ Cube A B (10^9*e) := by
  obtain ⟨V,v,h⟩ := product_exists m unit p p
  have le : e ≤ 10000*e := by linarith only [m.pos]
  obtain ⟨B,y,g⟩ := product_exists (m.enlarge le) (unit.enlarge le) (p.enlarge le) v
  have t : 10000*(10000*e) ≤ 10^9*e := by linarith only [m.pos]
  refine ⟨B,y.enlarge t,Cube.enlarge (two_cube
    (Two.enlarge h (by linarith only [m.pos])) g) (by linarith only [m.pos])⟩

end Bag
