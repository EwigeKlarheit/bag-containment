import Bag.Block
import Mathlib.Data.Fintype.Sum

/- Finite-control walks used by the two-register arithmetic blocks.
   A partial walk is proved by prepending instructions to a continuation
   which has positive length. The final instruction tests an empty counter. -/
namespace Bag.Reg.BlockSteps
variable {σ : Type} {k : ℕ} {p : σ → Ins σ} {a b u v w z : ℕ} {s t d : σ}

theorem before {op : Ins σ} (e : p s = op) (f : Fires op u v t a b)
    (h : Progress p t a b d w z) : Progress p s u v d w z := by
  obtain ⟨n,q⟩ := h
  exact ⟨n+1,.cons (e.symm ▸ f) q⟩

theorem finish {op : Ins σ} (e : p s = op) (f : Fires op u v d w z) :
    Progress p s u v d w z := ⟨0,.cons (e.symm ▸ f) (.nil ..)⟩

abbrev Cell (k : ℕ) := Fin (k+1)

def plusA (j : Cell k → σ) (p : σ → Ins σ) :=
  ∀ i (hi : i < k), p (j ⟨i+1,Nat.succ_lt_succ hi⟩) =
    .add₂ (j ⟨i,Nat.lt_succ_of_lt hi⟩)

def plusB (j : Cell k → σ) (p : σ → Ins σ) :=
  ∀ i (hi : i < k), p (j ⟨i+1,Nat.succ_lt_succ hi⟩) =
    .add₃ (j ⟨i,Nat.lt_succ_of_lt hi⟩)

variable {j : Cell k → σ}

/-- Finish the last r pending increments of register A. -/
theorem addA (step : plusA j p) (r : ℕ) (hr : r ≤ k)
    (h : Progress p (j 0) (a+r) b d w z) :
    Progress p (j ⟨r,Nat.lt_succ_of_le hr⟩) a b d w z := by
  induction r generalizing a with
  | zero => exact h
  | succ i ih =>
    apply before (step i hr) (.plus₂ ..)
    apply ih (Nat.le_of_lt hr)
    rw [show a + 1 + i = a + (i+1) by omega]
    exact h

theorem addB (step : plusB j p) (r : ℕ) (hr : r ≤ k)
    (h : Progress p (j 0) a (b+r) d w z) :
    Progress p (j ⟨r,Nat.lt_succ_of_le hr⟩) a b d w z := by
  induction r generalizing b with
  | zero => exact h
  | succ i ih =>
    apply before (step i hr) (.plus₃ ..)
    apply ih (Nat.le_of_lt hr)
    rw [show b + 1 + i = b + (i+1) by omega]
    exact h

/-- Transfer B to A, multiplying the transferred amount by k. -/
theorem transfer (step : plusA j p) (test : p (j 0) = .test₃ d (j (Fin.last k))) (a b : ℕ) :
    Progress p (j 0) a b d (a+k*b) 0 := by
  induction b generalizing a with
  | zero =>
    rw [Nat.mul_zero]
    exact finish test (.empty₃ ..)
  | succ b ih =>
    apply before test (.minus₃ ..)
    apply addA step k (Nat.le_refl k)
    rw [Nat.mul_succ,show a + (k*b + k) = (a+k)+k*b by omega]
    exact ih (a+k)

/-- Transfer A to B before a second program restores the main register. -/
theorem transfer_back (step : plusB j p) (test : p (j 0) = .test₂ t (j (Fin.last k)))
    (a b : ℕ) (done : Progress p t 0 (b+k*a) d w z) :
    Progress p (j 0) a b d w z := by
  induction a generalizing b with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero] at done
    exact before test (.empty₂ ..) done
  | succ a ih =>
    apply before test (.minus₂ ..)
    apply addB step k (Nat.le_refl k)
    apply ih
    rw [Nat.mul_succ,show b + (k*a + k) = (b+k)+k*a by omega] at done
    exact done

/-- In the first phase of division the finite control counts how many
    decrements have already been performed in the current group. -/
def Decs (j : Cell k → σ) (p : σ → Ins σ) :=
  ∀ i (hi : i < k), ∃ e, p (j ⟨i,Nat.lt_succ_of_lt hi⟩) =
    .test₂ e (j ⟨i+1,Nat.succ_lt_succ hi⟩)

theorem take (step : Decs j p) (r : ℕ) (hr : r ≤ k)
    (h : Progress p (j ⟨r,Nat.lt_succ_of_le hr⟩) a b d w z) :
    Progress p (j 0) (a+r) b d w z := by
  induction r generalizing a with
  | zero => exact h
  | succ i ih =>
    obtain ⟨_,e⟩ := step i hr
    rw [show a + (i+1) = a + 1 + i by omega]
    exact ih (a:=a+1) (Nat.le_of_lt hr) (before e (.minus₂ ..) h)

theorem groups (step : Decs j p) (next : p (j (Fin.last k)) = .add₃ (j 0))
    (q r b : ℕ) (done : Progress p (j 0) r (b+q) d w z) :
    Progress p (j 0) (k*q+r) b d w z := by
  induction q generalizing b with
  | zero => simpa only [Nat.mul_zero,Nat.zero_add] using done
  | succ q ih =>
    rw [Nat.mul_succ,show (k*q+k)+r = (k*q+r)+k by omega]
    apply take step k (Nat.le_refl k)
    apply before next (.plus₃ ..)
    apply ih
    rw [show b + 1 + q = b + (q+1) by omega]
    exact done

#print axioms transfer
#print axioms transfer_back
#print axioms groups
end Bag.Reg.BlockSteps
