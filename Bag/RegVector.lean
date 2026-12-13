import Bag.RegMacros
import Mathlib.Computability.Primrec.List

/- Register allocation for functions of a vector of natural numbers. The
   environment can alias input positions. Scratch registers need no invariant. -/
namespace Bag.Reg.Compiler
open List.Vector

abbrev Vec (n : ℕ) := List.Vector ℕ n

def Holds {n : ℕ} (e : Fin n → ℕ) (x : Memory) (v : Vec n) : Prop :=
  ∀ i, x (e i) = v.get i

theorem Holds.keep {n k : ℕ} {e : Fin n → ℕ} {x y : Memory} {v : Vec n} (h : Holds e x v)
    (hk : ∀ i, e i < k) (hxy : Keeps k x y) : Holds e y v :=
  fun i => (hxy _ (hk i)).trans (h i)

def Compiles {n : ℕ} (f : Vec n → ℕ) : Prop :=
  ∀ (k : ℕ) (e : Fin n → ℕ), (∀ i, e i < k) →
    ∃ a : Cmd, ∀ x v, Holds e x v → ∃ y, Exec a x y ∧ Keeps k x y ∧ y k = f v

theorem get {n : ℕ} (j : Fin n) : Compiles (fun v : Vec n => v.get j) := by
  intro k e hk
  refine ⟨copy (e j) k (k + 1), fun x v h => ?_⟩
  have hj := hk j
  obtain ⟨y, ey, yy, yp⟩ := copy_exec (i:=e j) (o:=k) (w:=k+1) (by omega) (by omega) (by omega) x
  exact ⟨y, ey, fun i hi => yp _ (by omega) (by omega), yy.trans (h j)⟩

theorem zero : Compiles (fun _ : Vec 0 => 0) := by
  intro k e _
  refine ⟨clear k, fun x v h => ?_⟩
  obtain ⟨y, ey, yy, yp⟩ := clear_exec k x
  exact ⟨y, ey, fun i hi => yp _ (by omega), yy⟩

theorem succ : Compiles (fun v : Vec 1 => Nat.succ v.head) := by
  intro k e hk
  obtain ⟨a, ha⟩ := get (n:=1) 0 k e hk
  refine ⟨.seq a (.add k), fun x v h => ?_⟩
  obtain ⟨y, ey, yp, yy⟩ := ha x v h
  refine ⟨_, .seq ey (.add _ _), fun i hi => (inc_away _ (by omega)).trans (yp _ hi), ?_⟩
  simp [inc_at, yy, get_zero]

/-- Place the outputs of an arbitrary finite list of computations consecutively. -/
theorem arguments {m n : ℕ} (g : Fin n → Vec m → ℕ) (hg : ∀ j, Compiles (g j))
    (k : ℕ) (e : Fin m → ℕ) (hk : ∀ i, e i < k) :
    ∃ a : Cmd, ∀ x v, Holds e x v → ∃ y, Exec a x y ∧ Keeps k x y ∧
      ∀ i : Fin n, y (k + i.val) = g i v := by
  induction n generalizing k with
  | zero => exact ⟨.nop, fun x v _ => ⟨x, .nop _, fun _ _ => rfl, fun i => i.elim0⟩⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := hg 0 k e hk
    obtain ⟨b, hb⟩ := ih (fun j => g j.succ) (fun j => hg j.succ) (k+1)
      (fun i => Nat.lt_succ_of_lt (hk i))
    refine ⟨.seq a b, fun x v h => ?_⟩
    obtain ⟨y, ey, xy, yk⟩ := ha x v h
    obtain ⟨z, ez, yz, zk⟩ := hb y v (h.keep hk xy)
    refine ⟨z, .seq ey ez, xy.trans (yz.weaken (by omega)), ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact (yz k (by omega)).trans yk
    | succ j =>
      rw [show k + j.succ.val = k + 1 + j.val by simp; omega]
      exact zk j

theorem comp {m n : ℕ} {f : Vec n → ℕ} (g : Fin n → Vec m → ℕ)
    (hf : Compiles f) (hg : ∀ j, Compiles (g j)) :
    Compiles (fun v => f (ofFn fun j => g j v)) := by
  intro k e hk
  obtain ⟨a, ha⟩ := arguments g hg (k+1) e (fun i => Nat.lt_succ_of_lt (hk i))
  obtain ⟨b, hb⟩ := hf (k+1+n) (fun j => k+1+j.val) (fun j => by dsimp; omega)
  refine ⟨.seq a (.seq b (copy (k+1+n) k (k+1+n+1))), fun x v h => ?_⟩
  obtain ⟨y, ey, xy, gy⟩ := ha x v h
  obtain ⟨z, ez, yz, zz⟩ := hb y (ofFn fun j => g j v) (fun j => by simp [gy])
  obtain ⟨t, et, tt, zt⟩ := copy_exec (i:=k+1+n) (o:=k) (w:=k+1+n+1)
    (by omega) (by omega) (by omega) z
  refine ⟨t, .seq ey (.seq ez et), fun i hi => ?_, tt.trans zz⟩
  exact (zt i (by omega) (by omega)).trans
    ((yz i (by omega)).trans (xy i (by omega)))

#print axioms comp
end Bag.Reg.Compiler
