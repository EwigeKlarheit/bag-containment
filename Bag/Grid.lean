import Bag.Exchange
import Bag.Carry
import Bag.Ladder

namespace Bag

variable {α : Type*} [SemilatticeSup α] [OrderBot α] [Info α]
variable {b : Frame α} {e : ℝ} {A B : Arr α}

def scale (e : ℝ) (n : ℕ) := (10^20 : ℝ)^n * e

@[simp] theorem sc0 : scale e 0 = e := by simp [scale]
theorem scs (e : ℝ) (n : ℕ) : scale e (n+1) = 10^20 * scale e n := by
  unfold scale; rw [pow_succ]; ring
theorem sc_pos (ne : 0 ≤ e) (n : ℕ) : 0 ≤ scale e n := by unfold scale; positivity
theorem sc_mono (ne : 0 ≤ e) {k n : ℕ} (le : k ≤ n) : scale e k ≤ scale e n := by
  induction n,le using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [scs]; linarith only [ih,sc_pos ne n]
theorem sc_le (ne : 0 ≤ e) (n : ℕ) : e ≤ scale e n := by
  simpa only [sc0] using sc_mono ne (Nat.zero_le n)

structure Start (b : Frame α) (e : ℝ) where
  zero : Arr α
  two : Arr α
  three : Arr α
  base : Base b e
  one : Good b e b.E
  iz : Good b e zero
  it : Good b e two
  ih : Good b e three
  x2 : Two zero zero two e
  x3 : Cube zero three e

theorem square_exists [Extract α] (m : Base b e) (s : Good b e b.E) (p : Good b e A) :
    ∃ B, Good b (10^9*e) B ∧ Two A A B (10^9*e) := by
  obtain ⟨B,v,g⟩ := product_exists m s p p
  have inc : 10000*e ≤ 10^9*e := by linarith only [m.pos]
  exact ⟨B,v.enlarge inc,Two.enlarge g inc⟩

noncomputable def build₂ (b : Frame α) (d : ℝ) (A : Arr α) : Arr α := by
  classical
  exact if h : ∃ B, Good b (10^9*d) B ∧ Two A A B (10^9*d)
    then Classical.choose h else A

noncomputable def build₃ (b : Frame α) (d : ℝ) (A : Arr α) : Arr α := by
  classical
  exact if h : ∃ B, Good b (10^9*d) B ∧ Cube A B (10^9*d)
    then Classical.choose h else A

namespace Start
variable (s : Start b e)

noncomputable def W : ℕ → ℕ → Arr α
  | 0,0 => s.zero
  | 0,v+1 => if v = 0 then s.three else build₃ b (scale e v) (W 0 v)
  | u+1,v => if u+v = 0 then s.two else build₂ b (scale e (u+v)) (W u v)
termination_by u v => u+v

@[simp] theorem W00 : s.W 0 0 = s.zero := by rw [W]
@[simp] theorem W10 : s.W 1 0 = s.two := by rw [W]; simp
@[simp] theorem W01 : s.W 0 1 = s.three := by rw [W]; simp

variable [Extract α]
theorem next₂ (u v : ℕ) (h : Good b (scale e (u+v)) (s.W u v)) :
    Good b (10^9*scale e (u+v)) (s.W (u+1) v) ∧
    Two (s.W u v) (s.W u v) (s.W (u+1) v) (10^9*scale e (u+v)) := by
  by_cases eq : u+v = 0
  · have hu : u = 0 := by omega
    have hv : v = 0 := by omega
    subst u; subst v; rw [W10,W00,sc0]
    have l : e ≤ 10^9*e := by linarith only [s.base.pos]
    exact ⟨s.it.enlarge l,Two.enlarge s.x2 l⟩
  have l := sc_le s.base.pos (u+v)
  have r := square_exists (s.base.enlarge l) (s.one.enlarge l) h
  rw [W, if_neg eq, build₂, dif_pos r]
  exact Classical.choose_spec r

theorem next₃ (v : ℕ) (h : Good b (scale e v) (s.W 0 v)) :
    Good b (10^9*scale e v) (s.W 0 (v+1)) ∧
    Cube (s.W 0 v) (s.W 0 (v+1)) (10^9*scale e v) := by
  by_cases eq : v = 0
  · subst v; rw [W01,W00,sc0]
    have l : e ≤ 10^9*e := by linarith only [s.base.pos]
    exact ⟨s.ih.enlarge l,Cube.enlarge s.x3 l⟩
  have l := sc_le s.base.pos v
  have r := cube_exists (s.base.enlarge l) (s.one.enlarge l) h
  rw [W, if_neg eq, build₃, dif_pos r]
  exact Classical.choose_spec r

theorem row (v : ℕ) : Good b (scale e v) (s.W 0 v) := by
  induction v with
  | zero => rw [W00,sc0]; exact s.iz
  | succ v ih =>
    apply (s.next₃ v ih).1.enlarge
    rw [scs]
    linarith only [sc_pos s.base.pos v]

theorem grid (u v : ℕ) : Good b (scale e (u+v)) (s.W u v) := by
  induction u with
  | zero => rw [Nat.zero_add]; exact s.row v
  | succ u ih =>
    apply (s.next₂ u v ih).1.enlarge
    rw [show u.succ + v = u+v+1 by omega, scs]
    linarith only [sc_pos s.base.pos (u+v)]

theorem upper₂ (u v : ℕ) :
    Good b (10^9*scale e (u+v)) (s.W (u+1) v) ∧
    Two (s.W u v) (s.W u v) (s.W (u+1) v) (10^9*scale e (u+v)) :=
  s.next₂ u v (s.grid u v)

theorem upper₃ (u v : ℕ) :
    Good b (10^9*scale e (u+v)) (s.W u (v+1)) ∧
    Cube (s.W u v) (s.W u (v+1)) (10^12*scale e (u+v)) := by
  induction u with
  | zero =>
    rw [Nat.zero_add]
    obtain ⟨g,r⟩ := s.next₃ v (s.row v)
    exact ⟨g,Cube.enlarge r (by linarith only [sc_pos s.base.pos v])⟩
  | succ u ih =>
    rw [show u.succ+v = u+(v+1) by omega]
    obtain ⟨top,eq₁⟩ := s.upper₂ u (v+1)
    refine ⟨top,?_⟩
    obtain ⟨bot,eq₂⟩ := s.upper₂ u v
    have grow : scale e (u+(v+1)) = 10^20 * scale e (u+v) := by
      rw [← Nat.add_assoc, scs]
    have h := sc_pos s.base.pos (u+v)
    have h₁ : scale e (u+v) ≤ 10^9*scale e (u+(v+1)) := by
      linarith only [h,grow]
    have h₂ : 10^9*scale e (u+v) ≤ 10^9*scale e (u+(v+1)) := by
      linarith only [h,grow]
    have h₃ : 10^12*scale e (u+v) ≤ 10^9*scale e (u+(v+1)) := by
      linarith only [h,grow]
    have m := s.base.enlarge ((sc_le s.base.pos (u+v)).trans h₁)
    intro i h l j a c d f g k
    exact Cube.enlarge
      (exchange m ((s.grid u v).enlarge h₁) top (bot.enlarge h₂)
        (Two.enlarge eq₂ h₂) (Cube.enlarge ih.2 h₃) eq₁)
      (by linarith only [sc_pos s.base.pos (u+(v+1))]) a c d f g k

#print axioms upper₃

end Start
end Bag
