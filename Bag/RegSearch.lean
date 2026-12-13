import Bag.RegMacros

/- Unbounded search for the first successful bounded computation. The step
   number is in register 1. A nonzero register 2 requests one further step. -/
namespace Bag.Reg.Compiler

variable {b : Cmd} {f : ℕ → ℕ → ℕ}

def Test (f : ℕ → ℕ → ℕ) (b : Cmd) : Prop :=
  ∀ x, ∃ y, Exec b (dec x 2) y ∧ y 0 = x 0 ∧ y 1 = x 1 + 1 ∧ y 2 = f (x 0) (x 1)

theorem search_complete (h : Test f b) (m : ℕ) (x : Memory) (hit : f (x 0) (x 1 + m) = 0) :
    ∃ y, Exec (.loop 2 b) x y := by
  induction m generalizing x with
  | zero =>
    by_cases e : x 2 = 0
    · exact ⟨x, .done e⟩
    obtain ⟨y, ey, _, _, flag⟩ := h x
    exact ⟨y, .step e ey (.done (flag.trans hit))⟩
  | succ m ih =>
    by_cases e : x 2 = 0
    · exact ⟨x, .done e⟩
    obtain ⟨y, ey, y0, y1, _⟩ := h x
    have hy : f (y 0) (y 1 + m) = 0 := by
      rw [y0, y1, show x 1 + 1 + m = x 1 + m.succ by omega]
      exact hit
    obtain ⟨z, ez⟩ := ih y hy
    exact ⟨z, .step e ey ez⟩

theorem search_sound (h : Test f b) {x y : Memory} (e : Exec (.loop 2 b) x y) :
    x 2 ≠ 0 → ∃ m, f (x 0) m = 0 := by
  generalize hc : Cmd.loop 2 b = c at e
  induction e with
  | nop | add | seq => cases hc
  | done h0 => cases hc; intro hn; exact (hn h0).elim
  | @step i a x y z _ ex _ _ ih =>
    cases hc
    intro _
    obtain ⟨u, eu, u0, _, uf⟩ := h x
    cases unique ex eu
    by_cases e : y 2 = 0
    · exact ⟨x 1, uf.symm.trans e⟩
    rw [← u0]
    exact ih rfl e

theorem search (h : Test f b) (n : ℕ) :
    Terminates (.seq (.add 2) (.loop 2 b)) n ↔ ∃ m, f n m = 0 := by
  have x0 : inc (input n) 2 0 = n := by simp [inc, input, put]
  have x1 : inc (input n) 2 1 = 0 := by simp [inc, input, put]
  constructor
  · rintro ⟨y, ey⟩
    cases ey with
    | seq e g =>
      cases e
      have r := search_sound h g (by rw [inc_at]; omega)
      rwa [x0] at r
  · rintro ⟨m, hm⟩
    obtain ⟨y, ey⟩ := search_complete h m (inc (input n) 2) (by rwa [x0, x1, Nat.zero_add])
    exact ⟨y, .seq (.add _ _) ey⟩

theorem test_of_binary {a : Cmd}
    (ha : ∀ x, ∃ y, Exec a x y ∧ y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = f (x 0) (x 1)) :
    Test f (.seq a (.add 1)) := by
  intro x
  obtain ⟨y, ey, y0, y1, y2⟩ := ha (dec x 2)
  refine ⟨_, .seq ey (.add _ _), ?_, ?_, ?_⟩
  · rw [inc_away _ (by decide), y0, dec_away _ (by decide)]
  · rw [inc_at, y1, dec_away _ (by decide)]
  · rw [inc_away _ (by decide), y2, dec_away _ (by decide), dec_away _ (by decide)]

#print axioms search
end Bag.Reg.Compiler
