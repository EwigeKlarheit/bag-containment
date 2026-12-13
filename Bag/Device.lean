import Bag.Transfer

namespace Bag
variable {α : Type*} [SemilatticeSup α] [OrderBot α] [Info α]
variable {b : Frame α} {e : ℝ} {A B G : Arr α}
variable {h l : Ix} {S T Y Z R : Ix → α} {s : Start b e} {u v w t n : ℕ}

/-- A single prescribed square at one endpoint (no unbounded hypotheses).
    The other squares will be proved by the entropy calculus. -/
def Motion (s : Start b e) (G : Arr α) (u v w t n : ℕ) : Prop :=
  ∃ a c d f x y z : ℕ, a+c ≤ z ∧ d+f ≤ z ∧ z ≤ 1 ∧ z+x+y ≤ n ∧
    u = a+x ∧ v = c+y ∧ w = d+x ∧ t = f+y ∧
    Box G (s.W a c) (s.W d f) e

structure BasePort (s : Start b e) (Y Z T : Ix → α) (G : Arr α) (R : Ix → α)
    (u v w t n : ℕ) : Prop where
  gg : Good b e G
  motion : Motion s G u v w t n
  loc : LocalVar b e R
  send : Carry G Y R e
  fixed : Carry G Z Z e
  inc : ∀ i, C (R i) (T i) ≤ e

/-- Singleton instruction or an exit selected by a residue. D is read at a
    natural argument; the application supplies D(r mod b) for b=2 or b=3. -/
def Chosen (s : Start b e) (S Y Z : Ix → α) (u v : ℕ) : Prop :=
  (∀ i, C (S i) (Y i) ≤ e) ∨
    ∃ (Y' : Ix → α) (D : ℕ → Ix → α),
      LocalVar b e Y' ∧ (∀ r, LocalVar b e (D r)) ∧
      (∀ i, C (Z i) (D 0 i) ≤ e) ∧ Start.Shift D s.zero 1 e ∧
      (∀ i, C (S i) (Y i ⊔ Y' i) ≤ e) ∧
      (∀ i, J (Y' i) (D (Start.code u v) i) (Y i) ≤ e)

structure Event (s : Start b e) (S T Z : Ix → α) (u v w t n : ℕ) where
  Y : Ix → α
  G₀ : Arr α
  G₁ : Arr α
  R₀ : Ix → α
  R₁ : Ix → α
  y : LocalVar b e Y
  active : Chosen s S Y Z u v
  p : BasePort s Y Z T G₀ R₀ u v w t n
  q : BasePort s Y Z T G₁ R₁ u v w t n
  ind : ∀ i, I (R₀ i) (R₁ i) ≤ e

theorem Motion.height (a : Motion s G u v w t n) : u+v ≤ n ∧ w+t ≤ n := by
  obtain ⟨a,c,d,f,x,y,z,ac,df,_,r,ua,vc,wd,tf,_⟩ := a
  omega

variable [Extract α]

theorem BasePort.port (p : BasePort s Y Z T G R u v w t n) :
    Port b (scale e n) (s.W u v) (s.W w t) Y Z T G R := by
  have le := sc_le s.base.pos n
  refine ⟨p.gg.enlarge le,?_, LocalVar.enlarge p.loc le, Carry.enlarge p.send le,
    Carry.enlarge p.fixed le, fun i => (p.inc i).trans le⟩
  obtain ⟨a,c,d,f,x,y,z,ac,df,_,r,ua,vc,wd,tf,box⟩ := p.motion
  rw [ua,vc,wd,tf]
  intro i h l j ih il ij hl hj lj
  exact Box.enlarge (s.all_boxes p.gg ac df box x y) (sc_mono s.base.pos r) ih il ij hl hj lj

theorem selected (p : Chosen s S Y Z u v) (y : LocalVar b e Y)
    (height : u+v ≤ n) (hl : h ≠ l) :
    J (S h) (Z l) (s.W u v h l) - 10*scale e n ≤ J (Y h) (Z l) (s.W u v h l) := by
  have le := sc_le s.base.pos n
  have mono := sc_mono s.base.pos height
  rcases p with direct | ⟨Y',D,ly,ld,base,rot,cover,wrong⟩
  · linarith only [direct h, le, sc_pos s.base.pos n,
      j_via (S h) (Z l) (Y h) (s.W u v h l)]
  · have decoded := s.all_shifts ld rot u v 0 hl
    rw [Nat.zero_add] at decoded
    exact discard (s.base.enlarge le) (((s.grid u v).edge hl).lfree.trans mono)
      ((y h).trans le) ((ly h).trans le) ((ld _ h).trans le)
      ((cover h).trans le) ((wrong h).trans le)
      (c_hop ((base l).trans le) (decoded.trans mono))

/-- Formula (76) with an existential successor. Both source and target
    information are bounded by single-variable entropy. -/
theorem advance (ev : Event s S T Z u v w t n) (z : LocalVar b e Z) (hl : h ≠ l) :
    ∃ i j, i ≠ j ∧
      2*J (S h) (Z l) (s.W u v h l) - 10000*scale e n ≤ J (T i) (Z j) (s.W w t i j) := by
  have le := sc_le s.base.pos n
  obtain ⟨su,sw⟩ := ev.p.motion.height
  exact step (S:=S) (s.base.enlarge le)
    ((s.grid u v).enlarge (sc_mono s.base.pos su))
    ((s.grid w t).enlarge (sc_mono s.base.pos sw))
    (LocalVar.enlarge ev.y le) (LocalVar.enlarge z le)
    ev.p.port ev.q.port (fun i => (ev.ind i).trans le)
    hl (selected ev.active ev.y su hl)

#print axioms advance
end Bag
