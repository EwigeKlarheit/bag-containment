import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Function.Basic

namespace Bag.Reg

abbrev Memory := ℕ → ℕ

def put (x : Memory) (i n : ℕ) : Memory := Function.update x i n
def inc (x : Memory) (i : ℕ) : Memory := put x i (x i + 1)
def dec (x : Memory) (i : ℕ) : Memory := put x i (x i - 1)
def input (n : ℕ) : Memory := put (fun _ => 0) 0 n

inductive Cmd where
  | nop
  | add (i : ℕ)
  | seq (a b : Cmd)
  | loop (i : ℕ) (body : Cmd)

/-- A loop tests its own register at entry to each iteration.
    Positive values are decremented *before* the body runs. -/
inductive Exec : Cmd → Memory → Memory → Prop where
  | nop (x) : Exec .nop x x
  | add (x i) : Exec (.add i) x (inc x i)
  | seq {a b x y z} : Exec a x y → Exec b y z → Exec (.seq a b) x z
  | done {i b x} : x i = 0 → Exec (.loop i b) x x
  | step {i b x y z} : x i ≠ 0 → Exec b (dec x i) y →
      Exec (.loop i b) y z → Exec (.loop i b) x z

def Terminates (a : Cmd) (n : ℕ) : Prop := ∃ y, Exec a (input n) y

end Bag.Reg
