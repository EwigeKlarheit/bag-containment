import Bag.Raw

/- Equal-length directed paths with colours 0..4. The code of a port
   occurs in the position of the crossing from band 1/2 to band 2/3. -/
namespace Bag.Raw.Corridor
noncomputable section

structure Path (n : ℕ) where
  lvl : ℕ → ℕ
  first : lvl 0 = 0
  last : lvl (n+2) = 4
  inside : ∀ i, i < n+1 → 0 < lvl (i+1) ∧ lvl (i+1) < 4
  slope : ∀ i, i < n+2 → lvl (i+1) = lvl i + 1 ∨ lvl i = lvl (i+1) + 1

variable {n b : ℕ}

def len (h b : ℕ) := 2 + 4*h + 2*b

def level (h : ℕ) (j : Fin (b+1)) (k : ℕ) : ℕ :=
  if k = 0 then 0 else if len h b + 2 ≤ k then 4 else
  if k ≤ 2*(h+j.val)+2 then 1+(k+1)%2 else 2+k%2

def band (h : ℕ) (j : Fin (b+1)) : Path (len h b) where
  lvl := level h j
  first := by simp [level]
  last := by simp [level]
  inside := by
    intro i hi
    unfold level
    split_ifs <;> first | contradiction | omega
  slope := by
    intro i hi
    have := j.isLt
    unfold level len at *
    split_ifs <;> first | contradiction | omega

theorem unique_band (h : ℕ) (i j : Fin (b+1))
    (eq : ∀ k, k ≤ len h b + 2 → (band h i).lvl k = (band h j).lvl k) :
    i = j := by
  have a := i.isLt
  have b' := j.isLt
  have x := eq (2*(h+i.val)+3) (by unfold len; omega)
  have y := eq (2*(h+j.val)+3) (by unfold len; omega)
  apply Fin.ext
  simp only [band,level,len] at x y
  split_ifs at x y <;> first | contradiction | omega

def NoThree (P : Path n) : Prop :=
  ∀ i, i + 3 ≤ n + 2 →
    P.lvl (i+3) ≠ P.lvl i + 3 ∧ P.lvl i ≠ P.lvl (i+3) + 3

theorem noThree_band (h : ℕ) (hh : 0 < h) (j : Fin (b+1)) :
    NoThree (band h j) := by
  intro i hi
  have u := j.isLt
  simp only [band, level, len] at *
  split_ifs <;> first | contradiction | omega

variable {V : Type}

def Step (P : Path n) (i : ℕ) (a b : V) (E : V → V → Prop) : Prop :=
  if P.lvl i < P.lvl (i+1) then E a b else E b a

def Walk (P : Path n) (x : ℕ → V) (E : V → V → Prop) : Prop :=
  ∀ i, i < n+2 → Step P i (x i) (x (i+1)) E

theorem respect {E : V → V → Prop} (L : V → ℕ) (bound : ∀ v, L v ≤ 4)
    (edge : ∀ u v, E u v → L v = L u + 1)
    (P : Path n) (x : ℕ → V) (walk : Walk P x E) :
    ∀ i, i ≤ n+2 → L (x i) = P.lvl i := by
  have aux (i : ℕ) (hi : i ≤ n+2) : L (x i) = L (x 0) + P.lvl i := by
    induction i with
    | zero => simp [P.first]
    | succ i ih =>
      have c := ih (by omega)
      have s := P.slope i hi
      specialize walk i hi
      unfold Step at walk
      split at walk <;> have := edge _ _ walk <;> first | contradiction | omega
  have h := aux (n+2) (by omega)
  rw [P.last] at h
  have z := bound (x (n+2))
  intro i hi
  rw [aux i hi]
  omega

theorem straight {E : V → V → Prop} (r : V → ℕ)
    (edge : ∀ u v, E u v → r u ≤ r v + 1 ∧ r v ≤ r u + 1)
    (P : Path n) (x : ℕ → V) (walk : Walk P x E)
    (start : r (x 0) = 0) (stop : r (x (n+2)) = n+2) :
    ∀ i, i ≤ n+2 → r (x i) = i := by
  have step (i : ℕ) (hi : i < n+2) : r (x (i+1)) ≤ r (x i) + 1 := by
    specialize walk i hi
    unfold Step at walk
    split at walk
    · exact (edge _ _ walk).2
    · exact (edge _ _ walk).1
  have ub (i : ℕ) (hi : i ≤ n+2) : r (x i) ≤ i := by
    induction i with
    | zero => omega
    | succ i ih => exact (step i hi).trans (Nat.succ_le_succ (ih (by omega)))
  have lb (i j : ℕ) (e : i+j = n+2) : i ≤ r (x i) := by
    induction j generalizing i with
    | zero => simp only [Nat.add_zero] at e; rw [e,stop]
    | succ j ih =>
      have := ih (i+1) (by omega)
      have := step i (by omega)
      omega
  exact fun i hi => le_antisymm (ub i hi) (lb i (n+2-i) (by omega))

#print axioms unique_band
#print axioms noThree_band
#print axioms respect
#print axioms straight
end
end Bag.Raw.Corridor
