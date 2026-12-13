import Bag.Program

namespace Bag
variable {σ τ : Type*}

variable {u v w t : ℕ} {op : Ins σ} {d : σ}

theorem Fires.single (h : Fires op u v d w t) : w+t ≤ u+v+1 := by
  cases h <;> omega

/-- Each destination has 127 waiting states. Delays leading to the same
    destination can be shared. -/
abbrev St (σ : Type*) := σ × Fin 128

def phase (t : ℕ) : Fin 128 := ⟨t%128,by omega⟩
def ticks (t : ℕ) : ℕ := (t+127)/128

def slow (prog : σ → Ins σ) (x : St σ) : Ins (St σ) :=
  if x.2.val = 0 then (prog x.1).map (fun d => (d,phase 1))
  else .stay (x.1, phase (x.2.val+1))

structure Run (prog : σ → Ins σ) where
  pc : ℕ → σ
  u : ℕ → ℕ
  v : ℕ → ℕ
  u0 : u 0 = 0
  v0 : v 0 = 0

namespace Run
variable {prog : σ → Ins σ} (r : Run prog)
def fires (n : ℕ) := Fires (prog (r.pc n)) (r.u n) (r.v n)
    (r.pc (n+1)) (r.u (n+1)) (r.v (n+1))

def pw (t : ℕ) : St σ := (r.pc (ticks t),phase t)

theorem height (n : ℕ) (h : ∀ k < n, r.fires k) : r.u n+r.v n ≤ n := by
  induction n with
  | zero => rw [r.u0,r.v0]
  | succ n ih =>
    exact (Fires.single (h n (by omega))).trans (Nat.add_le_add_right (ih fun k l => h k (by omega)) _)

theorem delay (n : ℕ) (h : ∀ k < n, r.fires k) (k : ℕ) (hk : k < 128*n) :
    Fires (slow prog (r.pw k)) (r.u (ticks k)) (r.v (ticks k))
      (r.pw (k+1)) (r.u (ticks (k+1))) (r.v (ticks (k+1))) := by
  simp only [pw,slow,phase]
  split
  next eq =>
    have a : ticks (k+1) = ticks k+1 := by unfold ticks; omega
    have b : (k+1)%128 = 1%128 := by omega
    simp only [a,b]
    exact (Fires.map (h (ticks k) (by unfold ticks; omega)) (fun d => (d,phase 1)))
  next ne =>
    have a : ticks (k+1) = ticks k := by unfold ticks; omega
    simp only [a,Nat.mod_add_mod]
    exact .hold ..

theorem halted (n : ℕ) (h : prog (r.pc n) = .halt) :
    slow prog (r.pw (128*n)) = .halt := by
  have a : ticks (128*n) = n := by unfold ticks; omega
  have b : 128*n%128 = 0 := by omega
  simp [slow,pw,phase,a,b,h,Ins.map]

variable {α : Type*} [SemilatticeSup α] [OrderBot α] [Info α]
variable {b : Frame α} {P : ℝ} {s : Start b (4*P)}
variable {Z : Ix → α} {d₂ : Residue s Z 2} {d₃ : Residue s Z 3}
variable (X : St σ → Ix → α) (hZ : LocalVar b (4*P) Z)

def trace (s : Start b (4*P)) (hZ : LocalVar b (4*P) Z) : Trace s Z :=
  ⟨fun k => X (r.pw k),fun k => r.u (ticks k),fun k => r.v (ticks k),r.u0,r.v0,hZ⟩

variable (ok : ∀ x, Valid X d₂ d₃ (X x) (slow prog x))
include ok in
theorem events (n : ℕ) (h : ∀ k < n, r.fires k) (k : ℕ) (hk : k < 128*n) :
    (r.trace X s hZ).executed k := by
  have upper (t : ℕ) (l : t ≤ k+1) : r.u (ticks t)+r.v (ticks t) ≤ 1+k/128 := by
    apply (r.height _ (fun j hj => h j (by unfold ticks at hj; omega))).trans
    unfold ticks; omega
  exact Valid.fires (X:=X) (dst:=r.pw (k+1)) (ok (r.pw k)) (r.delay n h k hk) (upper k (by omega)) (upper (k+1) le_rfl)

variable [Extract α]
include ok hZ in
theorem nonhalt (h : ∀ k, r.fires k) :
    J (X (r.pc 0,0) 0) (Z 1) (s.zero 0 1) ≤ 10^30*P :=
  (r.trace X s hZ).infinite (fun k => r.events X hZ ok (k+1) (fun j _ => h j) k (by omega))

include ok hZ in
theorem obstruction (n : ℕ) (h : ∀ k < n, r.fires k)
    (margin : 1+10^30*P < J (X (r.pc 0,0) 0) (Z 1) (s.zero 0 1)) :
    ∃ i, (2:ℝ)^(128*n) < H (X (r.pc n,0) i) := by
  have bound := (r.trace X s hZ).large (128*n) (r.events X hZ ok n h) margin
  have a : ticks (128*n) = n := by unfold ticks; omega
  have b : phase (128*n) = 0 := Fin.ext (by simp [phase])
  simpa only [trace,pw,a,b] using bound

#print axioms nonhalt
#print axioms obstruction
end Run
end Bag
