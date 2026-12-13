import Bag.Prefix
import Bag.Dichotomy

namespace Bag.Reg
variable {σ : Type} (p : σ → Ins σ) (s : σ)

abbrev finishedIn (n k : ℕ) : Prop :=
  Ends p n ((machine p s).pc k) ((machine p s).u k) ((machine p s).v k)

theorem hits {k n : ℕ} (h : p ((machine p s).pc (k+n)) = .halt) :
    ∃ m, m ≤ n ∧ finishedIn p s m k := by
  induction n generalizing k with
  | zero => exact ⟨0,le_rfl,.stop h⟩
  | succ n ih =>
    by_cases e : p ((machine p s).pc k) = .halt
    · exact ⟨0,Nat.zero_le _,.stop e⟩
    have run := running p s k e
    rw [show k+n.succ=k+1+n by omega] at h
    obtain ⟨m,le,a⟩ := ih h
    exact ⟨m+1,Nat.succ_le_succ le,.more run a⟩

theorem ends_at {k n : ℕ} (h : finishedIn p s n k) :
    p ((machine p s).pc (k+n)) = .halt := by
  induction n generalizing k with
  | zero =>
    cases h with
    | stop h => exact h
  | succ n ih =>
    cases h with
    | more f e =>
      have notHalt : p ((machine p s).pc k) ≠ .halt := by
        intro eq
        rw [eq] at f
        cases f
      obtain ⟨rfl,rfl,rfl⟩ := deterministic f (running p s k notHalt)
      rw [show k+n.succ=k+1+n by omega]
      exact ih e

theorem stops_iff : Stops p s ↔ ∃ m, Ends p m s 0 0 := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨m,_,a⟩ := hits p s (k:=0) (n:=n) (by simpa using h)
    exact ⟨m,a⟩
  rintro ⟨n,a⟩
  exact ⟨0+n,ends_at p s (k:=0) (n:=n) a⟩

namespace Control

def program (b : Block) (n : ℕ) := code b (2^n)
def start (b : Block) (n : ℕ) := beginAt b (2^n)

theorem exact_simulation (a : Cmd) (b : Block) (hc : Compiles evalStore a b) (n : ℕ) :
    Stops (program b n) (start b n) ↔ Terminates a n :=
  (stops_iff ..).trans (halt_iff a b hc n)

#print axioms exact_simulation
end Control
end Bag.Reg
