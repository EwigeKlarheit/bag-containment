import Bag.BlockSteps

/- Positive walks for multiplication and for the conditional division used
   in the prime-power simulation. No assumption is made on the instructions
   beyond the two exits. In particular, an exit may re-enter this block. -/
namespace Bag.Reg
open BlockSteps

namespace Arithmetic
variable {σ : Type} {k : ℕ}

def fromB (j : Cell k → σ) (out : σ) : Cell k → Ins σ
  | ⟨0,_⟩ => .test₃ out (j (Fin.last k))
  | ⟨i+1,hi⟩ => .add₂ (j ⟨i,Nat.lt_of_succ_lt hi⟩)

def fromA (j : Cell k → σ) (out : σ) : Cell k → Ins σ
  | ⟨0,_⟩ => .test₂ out (j (Fin.last k))
  | ⟨i+1,hi⟩ => .add₃ (j ⟨i,Nat.lt_of_succ_lt hi⟩)

/-- Multiplication needs k+3 labels. -/
def mul (k : ℕ) : Block where
  L := Cell k ⊕ Cell 1
  start := .inl 0
  code
    | .inl i => fromA (k:=k) (fun r => .inl (.inl r)) (.inl (.inr 0)) i
    | .inr i => fromB (k:=1) (fun r => .inl (.inr r)) (.inr false) i

theorem mul_ok (k : ℕ) : Multiply (mul k) k := by
  intro σ p j ret h x
  let f := fun i : Cell k => j (Sum.inl i)
  let g := fun i : Cell 1 => j (Sum.inr i)
  have up : plusB f p := fun i hi => h (Sum.inl ⟨i+1,Nat.succ_lt_succ hi⟩)
  have down : plusA g p := fun i hi => h (Sum.inr ⟨i+1,Nat.succ_lt_succ hi⟩)
  have start : p (f 0) = .test₂ (g 0) (f (Fin.last k)) := h (Sum.inl 0)
  have stop : p (g 0) = .test₃ (ret false) (g (Fin.last 1)) := h (Sum.inr 0)
  apply transfer_back up start x 0
  have back := transfer down stop 0 (k*x)
  simpa only [Nat.one_mul,Nat.zero_add] using back

/-- The control index is the size of the current incomplete group. The
    failure exit reuses the k-increment chain to restore the remainder. -/
def divTest (j : Cell k → σ) (bad : Cell k → σ) (ok : σ) (i : Cell k) : Ins σ :=
  if hi : i.val < k then
    .test₂ (if i.val = 0 then ok else bad i) (j ⟨i.val+1,Nat.succ_lt_succ hi⟩)
  else .add₃ (j 0)

/-- Division needs 2k+4 labels. -/
def div (k : ℕ) : Block where
  L := Cell k ⊕ Cell k ⊕ Cell 1
  start := .inl 0
  code
    | .inl i => divTest (k:=k) (fun r => .inl (.inl r)) (fun r => .inl (.inr (.inl r)))
        (.inl (.inr (.inr 0))) i
    | .inr (.inl i) => fromB (k:=k) (fun r => .inl (.inr (.inl r))) (.inr false) i
    | .inr (.inr i) => fromB (k:=1) (fun r => .inl (.inr (.inr r))) (.inr true) i

theorem div_ok (k : ℕ) (hk : 0 < k) : Divide (div k) k := by
  intro σ p j ret h x
  let f := fun i : Cell k => j (Sum.inl i)
  let g := fun i : Cell k => j (Sum.inr (Sum.inl i))
  let t := fun i : Cell 1 => j (Sum.inr (Sum.inr i))
  have down : plusA g p := fun i hi => h (Sum.inr (Sum.inl ⟨i+1,Nat.succ_lt_succ hi⟩))
  have back : plusA t p := fun i hi => h (Sum.inr (Sum.inr ⟨i+1,Nat.succ_lt_succ hi⟩))
  have failStop : p (g 0) = .test₃ (ret false) (g (Fin.last k)) := h (Sum.inr (Sum.inl 0))
  have okStop : p (t 0) = .test₃ (ret true) (t (Fin.last 1)) := h (Sum.inr (Sum.inr 0))
  have test (i : ℕ) (hi : i < k) :
      p (f ⟨i,Nat.lt_succ_of_lt hi⟩) =
        .test₂ (if i = 0 then t 0 else g ⟨i,Nat.lt_succ_of_lt hi⟩)
          (f ⟨i+1,Nat.succ_lt_succ hi⟩) := by
    unfold f
    rw [h]
    simp only [div,divTest,dif_pos hi,Ins.map]
    split <;> rfl
  have decs : Decs f p := fun i hi => ⟨_,test i hi⟩
  have full : p (f (Fin.last k)) = .add₃ (f 0) := by
    unfold f
    rw [h]
    simp only [div,divTest,Fin.val_last,lt_self_iff_false,dif_neg,not_false_eq_true,Ins.map]
    rfl
  have run (z : σ) (w : ℕ) (e : Progress p (f 0) (x%k) (x/k) z w 0) :
      Progress p (j (div k).start) x 0 z w 0 := by
    have all := groups decs full (x/k) (x%k) 0 (by simpa only [Nat.zero_add] using e :
      Progress p (f 0) (x%k) (0+x/k) z w 0)
    rw [Nat.div_add_mod] at all
    exact all
  constructor
  · intro dvd
    apply run
    rw [Nat.mod_eq_zero_of_dvd dvd]
    have first := test 0 hk
    rw [if_pos rfl] at first
    apply before first (.empty₂ ..)
    simpa only [Nat.one_mul,Nat.zero_add] using transfer back okStop 0 (x/k)
  · intro ndvd
    apply run
    have r := Nat.mod_lt x hk
    have ne : x % k ≠ 0 := fun e => ndvd (Nat.dvd_of_mod_eq_zero e)
    have testR := test (x%k) r
    rw [if_neg ne] at testR
    have restore := transfer down failStop (x%k) (x/k)
    rw [Nat.mod_add_div] at restore
    have tail := addA down (x%k) r.le (a:=0) (by simpa only [Nat.zero_add] using restore :
      Progress p (g 0) (0+x%k) (x/k) (ret false) x 0)
    have lastTest := before testR (.empty₂ ..) tail
    have rest := BlockSteps.take decs (x%k) r.le lastTest
    rwa [Nat.zero_add] at rest

end Arithmetic

theorem multiply_block (k : ℕ) (_hk : 2 ≤ k) : ∃ b : Block, Multiply b k :=
  ⟨Arithmetic.mul k,Arithmetic.mul_ok k⟩
theorem divide_block (k : ℕ) (hk : 2 ≤ k) : ∃ b : Block, Divide b k :=
  ⟨Arithmetic.div k,Arithmetic.div_ok k (by omega)⟩

#print axioms multiply_block
#print axioms divide_block
end Bag.Reg
