import Bag.Register

/- Elementary register macros. Every loop consumes one unit before executing its
   body. The copy macro works with arbitrary contents of the scratch register. -/
namespace Bag.Reg

namespace Compiler

theorem unique {a : Cmd} {x y z : Memory} (e : Exec a x y) (e' : Exec a x z) : y = z := by
  induction e generalizing z with
  | nop | add => cases e'; rfl
  | seq _ _ ih₁ ih₂ =>
    cases e' with
    | seq f g => cases ih₁ f; exact ih₂ g
  | done h =>
    cases e' with
    | done => rfl
    | step h' => exact (h' h).elim
  | step h _ _ ih₁ ih₂ =>
    cases e' with
    | done h' => exact (h h').elim
    | step _ f g => cases ih₁ f; exact ih₂ g

theorem inc_at (x : Memory) (i : ℕ) : inc x i i = x i + 1 := by simp [inc, put]
theorem inc_away {i j : ℕ} (x : Memory) (h : j ≠ i) : inc x i j = x j := by
  simp [inc, put, h]
theorem dec_at (x : Memory) (i : ℕ) : dec x i i = x i - 1 := by simp [dec, put]
theorem dec_away {i j : ℕ} (x : Memory) (h : j ≠ i) : dec x i j = x j := by
  simp [dec, put, h]

theorem drain (i : ℕ) (b : Cmd) (d : ℕ → ℕ) (d0 : d i = 0)
    (hb : ∀ x, ∃ y, Exec b x y ∧ ∀ j, y j = x j + d j) (x : Memory) :
    ∃ y, Exec (.loop i b) x y ∧ y i = 0 ∧ ∀ j, j ≠ i → y j = x j + x i * d j := by
  generalize hn : x i = n
  induction n generalizing x with
  | zero => exact ⟨x, .done hn, hn, fun j _ => by simp⟩
  | succ n ih =>
    obtain ⟨y, ey, hy⟩ := hb (dec x i)
    have hyi : y i = n := by rw [hy, d0, dec_at, hn]; simp
    obtain ⟨z, ez, hz, h⟩ := ih y hyi
    refine ⟨z, .step (by omega) ey ez, hz, fun j hj => ?_⟩
    rw [h j hj, hy, dec_away _ hj, Nat.succ_mul]
    omega

def clear (i : ℕ) : Cmd := .loop i .nop

theorem clear_exec (i : ℕ) (x : Memory) :
    ∃ y, Exec (clear i) x y ∧ y i = 0 ∧ ∀ j, j ≠ i → y j = x j := by
  simpa [clear] using drain i .nop (fun _ => 0) rfl (fun z => ⟨z, .nop z, fun _ => rfl⟩) x

def copy (i o w : ℕ) : Cmd :=
  .seq (clear o) (.seq (clear w) (.seq (.loop i (.seq (.add o) (.add w))) (.loop w (.add i))))

theorem copy_exec {i o w : ℕ} (io : i ≠ o) (iw : i ≠ w) (ow : o ≠ w) (x : Memory) :
    ∃ y, Exec (copy i o w) x y ∧ y o = x i ∧ ∀ j, j ≠ o → j ≠ w → y j = x j := by
  obtain ⟨p, ep, hp, hp'⟩ := clear_exec o x
  obtain ⟨q, eq, hq, hq'⟩ := clear_exec w p
  have qo : q o = 0 := (hq' o ow).trans hp
  have qi : q i = x i := (hq' i iw).trans (hp' i io)
  let d := fun j => if j = o ∨ j = w then 1 else 0
  have hb : ∀ z, ∃ y, Exec (.seq (.add o) (.add w)) z y ∧ ∀ j, y j = z j + d j := by
    intro z
    refine ⟨_, .seq (.add _ _) (.add _ _), fun j => ?_⟩
    by_cases jo : j = o
    · subst j; rw [inc_away _ ow, inc_at]; simp [d]
    by_cases jw : j = w
    · subst j; rw [inc_at, inc_away _ jo]; simp [d]
    rw [inc_away _ jw, inc_away _ jo]; simp [d, jo, jw]
  obtain ⟨r, er, hr, hr'⟩ := drain i _ d (by simp [d, io, iw]) hb q
  have ro : r o = x i := by rw [hr' o io.symm, qo, qi]; simp [d]
  have rw' : r w = x i := by rw [hr' w iw.symm, hq, qi]; simp [d]
  let c := fun j => if j = i then 1 else 0
  have ha : ∀ z, ∃ y, Exec (.add i) z y ∧ ∀ j, y j = z j + c j := by
    intro z
    refine ⟨_, .add _ _, fun j => ?_⟩
    by_cases ji : j = i
    · subst j; rw [inc_at]; simp [c]
    rw [inc_away _ ji]; simp [c, ji]
  obtain ⟨y, ey, _, yh⟩ := drain w _ c (by simp [c, iw.symm]) ha r
  refine ⟨y, .seq ep (.seq eq (.seq er ey)), ?_, fun j jo jw => ?_⟩
  · rw [yh o ow, ro]; simp [c, io.symm]
  rw [yh j jw, rw']
  by_cases ji : j = i
  · subst j; simp [hr, c]
  rw [hr' j ji, hq' j jw, hp' j jo]; simp [d, c, ji, jo, jw]

/-- Agreement on the protected registers. -/
def Keeps (k : ℕ) (x y : Memory) : Prop := ∀ j, j < k → y j = x j

theorem Keeps.trans {k : ℕ} {x y z : Memory} (xy : Keeps k x y) (yz : Keeps k y z) :
    Keeps k x z := fun j hj => (yz j hj).trans (xy j hj)

theorem Keeps.weaken {k l : ℕ} {x y : Memory} (xy : Keeps k x y) (h : l ≤ k) : Keeps l x y :=
  fun j hj => xy j (lt_of_lt_of_le hj h)

#print axioms unique
#print axioms copy_exec
end Compiler
end Bag.Reg
