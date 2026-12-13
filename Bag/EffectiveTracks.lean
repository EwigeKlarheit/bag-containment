import Bag.EffectiveCorridor

/- Every layer-respecting walk through a network of equal lengths stays
   on one port occurrence. Endpoints may be shared without restrictions. -/
namespace Bag.Raw.Corridor
noncomputable section
variable {A B T : Type} {n : ℕ}

structure Network (A B T : Type) (n : ℕ) where
  src : T → A
  dst : T → B
  way : T → Path n

abbrev Node (A B T : Type) (n : ℕ) := A ⊕ B ⊕ T × Fin (n+1)

namespace Network
variable (s : Network A B T n)

def atPos (t : T) (i : ℕ) : Node A B T n :=
  if i = 0 then .inl (s.src t)
  else if h : i < n+2 then .inr (.inr (t,⟨i-1,by omega⟩))
  else .inr (.inl (s.dst t))

@[simp] theorem at_zero (t : T) : s.atPos t 0 = .inl (s.src t) := by simp [atPos]
@[simp] theorem at_last (t : T) : s.atPos t (n+2) = .inr (.inl (s.dst t)) := by simp [atPos]

theorem at_inj (t u : T) (i : ℕ) (hi : 0 < i) (hj : i < n+2)
    (e : s.atPos t i = s.atPos u i) : t = u := by
  simpa [atPos,hi.ne',hj] using e

def lvl : Node A B T n → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 4
  | .inr (.inr (t,i)) => (s.way t).lvl (i.val+1)

def rank : Node A B T n → ℕ
  | .inl _ => 0
  | .inr (.inl _) => n+2
  | .inr (.inr (_,i)) => i.val+1

theorem bounds (v : Node A B T n) : s.lvl v ≤ 4 ∧
    (s.lvl v = 0 → rank v = 0) ∧ (s.lvl v = 4 → rank v = n+2) := by
  rcases v with a|b|⟨t,i⟩
  · simp [lvl,rank]
  · simp [lvl,rank]
  · simp only [lvl,rank]
    have := (s.way t).inside i i.isLt
    omega

theorem at_formula (t : T) (i : ℕ) (hi : i ≤ n+2) :
    s.lvl (s.atPos t i) = (s.way t).lvl i ∧ rank (s.atPos t i) = i := by
  by_cases z : i = 0
  · subst i; simp [lvl,rank,(s.way t).first]
  by_cases u : i = n+2
  · subst i; simp [lvl,rank,(s.way t).last]
  simp [atPos,z,show i < n+2 by omega,lvl,rank,show i-1+1=i by omega]

def edge (x y : Node A B T n) : Prop :=
  ∃ t i, i < n+2 ∧ ((x = s.atPos t i ∧ y = s.atPos t (i+1)) ∨
    (y = s.atPos t i ∧ x = s.atPos t (i+1))) ∧ s.lvl y = s.lvl x + 1

theorem distance (x y : Node A B T n) (h : s.edge x y) :
    rank x ≤ rank y + 1 ∧ rank y ≤ rank x + 1 := by
  obtain ⟨t,i,hi,h,_⟩ := h
  have p := (s.at_formula t i (by omega)).2
  have q := (s.at_formula t (i+1) hi).2
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem directed (x y : Node A B T n) (h : s.edge x y) :
    s.lvl y = s.lvl x + 1 := by
  obtain ⟨_,_,_,_,r⟩ := h
  exact r

theorem follow (t : T) : Walk (s.way t) (s.atPos t) s.edge := by
  intro i hi
  have a := (s.at_formula t i (by omega)).1
  have b := (s.at_formula t (i+1) hi).1
  have c := (s.way t).slope i hi
  unfold Step
  split
  · exact ⟨t,i,hi,.inl ⟨rfl,rfl⟩,by omega⟩
  · exact ⟨t,i,hi,.inr ⟨rfl,rfl⟩,by omega⟩

theorem locate (x y : Node A B T n) (i : ℕ)
    (h : s.edge x y) : ∀ a b, ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
    rank a = i → rank b = i+1 → ∃ t, a = s.atPos t i ∧ b = s.atPos t (i+1) := by
  obtain ⟨t,j,hj,h,_⟩ := h
  have p := (s.at_formula t j (by omega)).2
  have q := (s.at_formula t (j+1) hj).2
  intro a b e ra rb
  have u : (a = s.atPos t j ∧ b = s.atPos t (j+1)) ∨
      (b = s.atPos t j ∧ a = s.atPos t (j+1)) := by
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    · exact h.symm
  rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain rfl : j = i := by omega
    exact ⟨t,rfl,rfl⟩
  · omega

theorem rigid (P : Path n) (x : ℕ → Node A B T n) (w : Walk P x s.edge) :
    ∃ t, ∀ i, i ≤ n+2 → x i = s.atPos t i ∧ P.lvl i = (s.way t).lvl i := by
  have hp := respect s.lvl (fun v => (s.bounds v).1) s.directed P x w
  have r := straight rank s.distance P x w
    ((s.bounds _).2.1 ((hp 0 (by omega)).trans P.first))
    ((s.bounds _).2.2 ((hp _ le_rfl).trans P.last))
  have step (i : ℕ) (hi : i < n+2) :
      ∃ t, x i = s.atPos t i ∧ x (i+1) = s.atPos t (i+1) := by
    have hw := w i hi
    unfold Step at hw
    split at hw
    · exact s.locate _ _ i hw _ _ (.inl ⟨rfl,rfl⟩) (r i (by omega)) (r _ hi)
    · exact s.locate _ _ i hw _ _ (.inr ⟨rfl,rfl⟩) (r i (by omega)) (r _ hi)
  obtain ⟨t,z,firstEdge⟩ := step 0 (by omega)
  have tr (i : ℕ) (hi : i ≤ n+2) : x i = s.atPos t i := by
    induction i with
    | zero => exact z
    | succ i ih =>
      by_cases u : i = 0
      · subst i
        -- use the initial edge itself, even when endpoints are shared
        exact firstEdge
      obtain ⟨q,c,e⟩ := step i hi
      have := s.at_inj q t i (by omega) hi (c.symm.trans (ih (by omega)))
      rw [e,this]
  refine ⟨t,fun i hi => ⟨tr i hi,?_⟩⟩
  rw [← hp i hi,tr i hi,(s.at_formula t i hi).1]

#print axioms follow
#print axioms rigid
end Network
end
end Bag.Raw.Corridor
