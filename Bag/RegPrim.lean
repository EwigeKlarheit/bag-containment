import Bag.RegVector

/- Compilation of primitive recursion. Register k holds the accumulated value,
   k+1 the number of finished iterations, and k+2 the remaining loop count. -/
namespace Bag.Reg.Compiler
open List.Vector

theorem iter {i : ℕ} {b : Cmd} (P : ℕ → Memory → Prop)
    (step : ∀ j x, P j x → x i ≠ 0 → ∃ y, Exec b (dec x i) y ∧ y i = x i - 1 ∧ P (j+1) y)
    (j : ℕ) (x : Memory) (h : P j x) : ∃ y, Exec (.loop i b) x y ∧ P (j + x i) y := by
  generalize hn : x i = m
  induction m generalizing j x with
  | zero => exact ⟨x, .done hn, h⟩
  | succ m ih =>
    have hne : x i ≠ 0 := by omega
    obtain ⟨y, ey, yi, hy⟩ := step j x h hne
    obtain ⟨z, ez, hz⟩ := ih (j+1) y hy (by omega)
    rw [show j + m.succ = j + 1 + m by omega]
    exact ⟨z, .step hne ey ez, hz⟩

def stepEnv {n : ℕ} (k : ℕ) (e : Fin (n+1) → ℕ) : Fin (n+2) → ℕ :=
  Fin.cases (k+1) (Fin.cases k (fun i => e i.succ))

theorem envBound {n k : ℕ} {e : Fin (n+1) → ℕ} (hk : ∀ i, e i < k) :
    ∀ i, stepEnv k e i < k+3 := by
  intro i
  cases i using Fin.cases with
  | zero => simp [stepEnv]
  | succ i =>
    cases i using Fin.cases with
    | zero => change k < k+3; omega
    | succ j => simp [stepEnv]; have := hk j.succ; omega

theorem stepInputs {n k : ℕ} {e : Fin (n+1) → ℕ} {x : Memory} {v : Vec (n+1)}
    (hk : ∀ i, e i < k) (hx : Holds e x v) {j r : ℕ} (hj : x (k+1) = j) (hr : x k = r) :
    Holds (stepEnv k e) (dec x (k+2)) (j ::ᵥ r ::ᵥ v.tail) := by
  intro i
  cases i using Fin.cases with
  | zero => simp [stepEnv, dec, put, hj]
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      rw [get_cons_succ, get_cons_zero]
      change dec x (k+2) k = r
      rw [dec_away _ (by omega), hr]
    | succ l =>
      have hne : e l.succ ≠ k+2 := by have := hk l.succ; omega
      simp [stepEnv, dec, put, hne, hx l.succ]
      exact (get_tail_succ v l).symm

def advance (k : ℕ) (b : Cmd) : Cmd :=
  .seq b (.seq (copy (k+3) k (k+4)) (.add (k+1)))

theorem advance_exec {k : ℕ} {b : Cmd} {x z : Memory}
    (ez : Exec b (dec x (k+2)) z) (zp : Keeps (k+3) (dec x (k+2)) z) :
    ∃ y, Exec (advance k b) (dec x (k+2)) y ∧ y (k+2) = x (k+2) - 1 ∧
      Keeps k x y ∧ y k = z (k+3) ∧ y (k+1) = x (k+1) + 1 := by
  obtain ⟨t, et, tk, tp⟩ := copy_exec (i:=k+3) (o:=k) (w:=k+4)
    (by omega) (by omega) (by omega) z
  refine ⟨_, .seq ez (.seq et (.add _ _)), ?_, ?_, ?_, ?_⟩
  · rw [inc_away _ (by omega), tp _ (by omega) (by omega), zp _ (by omega), dec_at]
  · intro j hj
    rw [inc_away _ (by omega), tp _ (by omega) (by omega), zp _ (by omega), dec_away _ (by omega)]
  · rw [inc_away _ (by omega), tk]
  · rw [inc_at, tp _ (by omega) (by omega), zp _ (by omega), dec_away _ (by omega)]

theorem prec {n : ℕ} {f : Vec n → ℕ} {g : Vec (n+2) → ℕ}
    (hf : Compiles f) (hg : Compiles g) : Compiles (fun v : Vec (n+1) =>
      v.head.rec (f v.tail) fun y r => g (y ::ᵥ r ::ᵥ v.tail)) := by
  intro k e hk
  obtain ⟨a, ha⟩ := hf k (fun i => e i.succ) (fun i => hk i.succ)
  obtain ⟨b, hb⟩ := hg (k+3) (stepEnv k e) (envBound hk)
  refine ⟨.seq a (.seq (clear (k+1)) (.seq (copy (e 0) (k+2) (k+3))
    (.loop (k+2) (advance k b)))), fun x v hv => ?_⟩
  obtain ⟨p, ep, xp, pk⟩ := ha x v.tail (fun i => (hv i.succ).trans (get_tail_succ v i).symm)
  obtain ⟨q, eq, q0, qp⟩ := clear_exec (k+1) p
  have he := hk 0
  obtain ⟨r, er, rc, rq⟩ := copy_exec (i:=e 0) (o:=k+2) (w:=k+3)
    (by omega) (by omega) (by omega) q
  have cnt : r (k+2) = v.head := by
    rw [rc, qp _ (by omega), xp _ he, hv 0, get_zero]
  let F : ℕ → ℕ := fun t => t.rec (f v.tail) fun j u => g (j ::ᵥ u ::ᵥ v.tail)
  let P := fun (j : ℕ) (s : Memory) => Keeps k x s ∧ s k = F j ∧ s (k+1) = j
  have base : P 0 r := by
    refine ⟨fun i hi => ?_, ?_, ?_⟩
    · rw [rq _ (by omega) (by omega), qp _ (by omega), xp i hi]
    · rw [rq _ (by omega) (by omega), qp _ (by omega), pk]; rfl
    · rw [rq _ (by omega) (by omega), q0]
  have step : ∀ j s, P j s → s (k+2) ≠ 0 →
      ∃ y, Exec (advance k b) (dec s (k+2)) y ∧ y (k+2) = s (k+2) - 1 ∧ P (j+1) y := by
    rintro j s ⟨xs, sk, sj⟩ _
    obtain ⟨z, ez, zp, zz⟩ := hb _ _ (stepInputs hk (hv.keep hk xs) sj sk)
    obtain ⟨y, ey, yc, sy, yk, yj⟩ := advance_exec ez zp
    exact ⟨y, ey, yc, xs.trans sy, yk.trans zz, yj.trans (congrArg Nat.succ sj)⟩
  obtain ⟨y, ey, hy⟩ := iter P step 0 r base
  rw [cnt, Nat.zero_add] at hy
  exact ⟨y, .seq ep (.seq eq (.seq er ey)), hy.1, hy.2.1⟩

theorem compile {n : ℕ} {f : Vec n → ℕ} (p : Nat.Primrec' f) : Compiles f := by
  induction p with
  | zero => exact zero
  | succ => exact succ
  | get i => exact get i
  | comp g _ _ hf hg => exact comp g hf hg
  | prec _ _ hf hg => exact prec hf hg

theorem binary {f : ℕ → ℕ → ℕ} (p : Primrec₂ f) :
    ∃ a : Cmd, ∀ x, ∃ y, Exec a x y ∧ y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = f (x 0) (x 1) := by
  obtain ⟨a, ha⟩ := compile (Nat.Primrec'.prim_iff₂.mpr p) 2 Fin.val (fun i => i.isLt)
  refine ⟨a, fun x => ?_⟩
  obtain ⟨y, ey, xy, yy⟩ := ha x (ofFn (fun i : Fin 2 => x i.val)) (fun i => by simp)
  refine ⟨y, ey, xy _ (by decide), xy _ (by decide), ?_⟩
  rw [yy]; simp

#print axioms compile
#print axioms binary
end Bag.Reg.Compiler
