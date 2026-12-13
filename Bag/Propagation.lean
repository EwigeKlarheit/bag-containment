import Bag.Grid

namespace Bag
variable {α : Type*} [SemilatticeSup α] [OrderBot α] [Info α] [Extract α]
variable {b : Frame α} {e : ℝ} {G : Arr α}

namespace Start
variable (s : Start b e)

theorem stage {u v n : ℕ} (p : u+v ≤ n) :
    Good b (10^12*scale e n) (s.W u v) ∧
    Good b (10^12*scale e n) (s.W (u+1) v) ∧
    Good b (10^12*scale e n) (s.W u (v+1)) ∧
    Two (s.W u v) (s.W u v) (s.W (u+1) v) (10^12*scale e n) ∧
    Cube (s.W u v) (s.W u (v+1)) (10^12*scale e n) := by
  have r := sc_mono s.base.pos p
  have h := sc_pos s.base.pos n
  have inc : 10^9*scale e (u+v) ≤ 10^12*scale e n := by linarith only [r,h]
  obtain ⟨a,c⟩ := s.upper₂ u v
  obtain ⟨d,f⟩ := s.upper₃ u v
  exact ⟨(s.grid u v).enlarge (by linarith only [r,h]),a.enlarge inc,d.enlarge inc,
    Two.enlarge c inc,Cube.enlarge f (by linarith only [r])⟩

theorem lift_box (g : Good b e G) {u v r t n : ℕ}
    (p : u+v ≤ n) (q : r+t ≤ n)
    (box : Box G (s.W u v) (s.W r t) (scale e n)) :
    Box G (s.W (u+1) v) (s.W (r+1) t) (scale e (n+1)) ∧
    Box G (s.W u (v+1)) (s.W r (t+1)) (scale e (n+1)) := by
  obtain ⟨s₀,s₂,s₃,h₂,h₃⟩ := s.stage p
  obtain ⟨_,t₂,t₃,j₂,j₃⟩ := s.stage q
  have h := sc_pos s.base.pos n
  have le : scale e n ≤ 10^12*scale e n := by linarith only [h]
  have eb := (sc_le s.base.pos n).trans le
  have cost : 1000*(10^12*scale e n) ≤ scale e (n+1) := by
    rw [scs]; linarith only [h]
  exact ⟨Box.enlarge (ladder₂ (s.base.enlarge eb) (g.enlarge eb) s₀ s₂ t₂
      (Box.enlarge box le) h₂ j₂) cost,
    Box.enlarge (ladder₃ (s.base.enlarge eb) (g.enlarge eb) s₀ s₃ t₃
      (Box.enlarge box le) h₃ j₃) cost⟩

theorem all_boxes (g : Good b e G) {u v r t height : ℕ}
    (p : u+v ≤ height) (q : r+t ≤ height)
    (origin : Box G (s.W u v) (s.W r t) e) (x y : ℕ) :
    Box G (s.W (u+x) (v+y)) (s.W (r+x) (t+y)) (scale e (height+x+y)) := by
  induction x with
  | zero =>
    induction y with
    | zero =>
      simp only [Nat.add_zero]
      intro i h l j a c d f k w
      exact Box.enlarge origin (sc_le s.base.pos height) a c d f k w
    | succ y ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
      exact (s.lift_box g (u:=u+0) (v:=v+y) (r:=r+0) (t:=t+y)
        (n:=height+0+y) (by omega) (by omega) ih).2
  | succ x ih =>
    rw [← Nat.add_assoc u x 1,← Nat.add_assoc r x 1,
      show height+x.succ+y = height+x+y+1 by omega]
    exact (s.lift_box g (u:=u+x) (v:=v+y) (r:=r+x) (t:=t+y)
      (n:=height+x+y) (by omega) (by omega) ih).1

#print axioms all_boxes

def Shift (R : ℕ → Ix → α) (A : Arr α) (k : ℕ) (d : ℝ) : Prop :=
  ∀ r, Carry A (R r) (R (r+k)) d

def code (u v : ℕ) := 2^u*3^v

theorem lift_shift {R : ℕ → Ix → α} (h : ∀ r, LocalVar b e (R r)) {u v : ℕ}
    (p : Shift R (s.W u v) (code u v) (scale e (u+v))) :
    Shift R (s.W (u+1) v) (code (u+1) v) (scale e (u+1+v)) ∧
    Shift R (s.W u (v+1)) (code u (v+1)) (scale e (u+(v+1))) := by
  obtain ⟨a,d,f,x,y⟩ := s.stage (le_rfl : u+v ≤ u+v)
  let k := code u v
  have pos := sc_pos s.base.pos (u+v)
  have le : scale e (u+v) ≤ 10^12*scale e (u+v) := by linarith only [pos]
  have eb := (sc_le s.base.pos (u+v)).trans le
  have cost : 1000*(10^12*scale e (u+v)) ≤ scale e (u+v+1) := by
    rw [scs]; linarith only [pos]
  constructor
  · intro r
    rw [show r + code (u+1) v = r+k+k by unfold k code; rw [pow_succ]; ring,
      show u+1+v = u+v+1 by omega]
    intro i j ij
    exact Carry.enlarge
      (carry₂ (s.base.enlarge eb) a d x (LocalVar.enlarge (h r) eb)
        (LocalVar.enlarge (h (r+k+k)) eb) (Carry.enlarge (p r) le)
        (Carry.enlarge (p (r+k)) le)) cost ij
  · intro r
    rw [show r + code u (v+1) = r+k+k+k by unfold k code; rw [pow_succ]; ring,
      show u+(v+1) = u+v+1 by omega]
    intro i j ij
    exact Carry.enlarge
      (carry₃ (s.base.enlarge eb) a f y (LocalVar.enlarge (h r) eb)
        (LocalVar.enlarge (h (r+k+k+k)) eb) (Carry.enlarge (p r) le)
        (Carry.enlarge (p (r+k)) le) (Carry.enlarge (p (r+k+k)) le)) cost ij

theorem all_shifts {R : ℕ → Ix → α} (h : ∀ r, LocalVar b e (R r))
    (p : Shift R s.zero 1 e) (u v : ℕ) :
    Shift R (s.W u v) (code u v) (scale e (u+v)) := by
  induction u with
  | zero =>
    induction v with
    | zero => simpa only [W00, Nat.add_zero, sc0, code, pow_zero, one_mul] using p
    | succ v ih => exact (s.lift_shift h ih).2
  | succ u ih => exact (s.lift_shift h ih).1

#print axioms all_shifts

end Start
end Bag
