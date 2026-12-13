import Bag.Register
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Factorization.Basic

/- The main counter stores the finite-support memory in the prime exponents
   of a positive integer. Registers not explicitly visited need no bound. -/
namespace Bag.Reg
noncomputable section

def prime (i : ℕ) := Nat.nth Nat.Prime i

theorem prime_ok (i : ℕ) : (prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i

theorem prime_ge (i : ℕ) : 2 ≤ prime i := (prime_ok i).two_le

theorem prime_inj : Function.Injective prime :=
  Nat.nth_injective Nat.infinite_setOf_prime

theorem prime_zero : prime 0 = 2 := Nat.nth_prime_zero_eq_two

def evalStore (m : ℕ) : Memory := fun i => m.factorization (prime i)

theorem store_input (n : ℕ) : evalStore (2^n) = input n := by
  rw [← prime_zero]
  funext i
  simp only [evalStore,(prime_ok 0).factorization_pow,Finsupp.single_apply,prime_inj.eq_iff,input]
  by_cases hi : i = 0 <;> simp [put,Function.update_apply,hi,eq_comm]

theorem store_mul (i m : ℕ) (h : 0 < m) :
    evalStore (prime i * m) = inc (evalStore m) i := by
  funext j
  simp only [evalStore,Nat.factorization_mul (prime_ok i).ne_zero h.ne',
    (prime_ok i).factorization,Finsupp.add_apply,Finsupp.single_apply,prime_inj.eq_iff,
    inc,put,Function.update_apply]
  by_cases hj : i = j
  · subst j; simp [Nat.add_comm]
  simp [hj,Ne.symm hj]

theorem store_dvd (i m : ℕ) (h : 0 < m) :
    prime i ∣ m ↔ evalStore m i ≠ 0 := by
  simp [evalStore,Nat.factorization_eq_zero_iff,prime_ok,h.ne']

theorem store_div (i m : ℕ) (_h : 0 < m) (d : prime i ∣ m) :
    evalStore (m / prime i) = dec (evalStore m) i := by
  funext j
  simp only [evalStore,Nat.factorization_div d,Finsupp.tsub_apply,(prime_ok i).factorization,
    Finsupp.single_apply,prime_inj.eq_iff,dec,put,Function.update_apply]
  by_cases hj : i = j
  · subst j; simp
  simp [hj,Ne.symm hj]

#print axioms store_input
#print axioms store_mul
#print axioms store_dvd
#print axioms store_div
end
end Bag.Reg
