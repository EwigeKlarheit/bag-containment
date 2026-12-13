import Bag.Rotation

namespace Bag.Rank
open Finset Start
variable {m h n L : ℕ} {σ : Type*} {prog : σ → Ins σ}
variable (r : Run prog)

def k (t : ℕ) := code (r.u t) (r.v t)

def FitsMod (m n L : ℕ) := ∀ t ≤ n, ∀ i < L, ∀ j < L, k r t*(mark i j+1) < m

theorem modulus (n L : ℕ) :
    ∃ m, 0 < m ∧ Nat.Coprime 6 m ∧ Wide m L ∧ FitsMod r m n L := by
  let A := (range L).sup (fun i => (range L).sup (mark i))
  let C := (range (n+1)).sup (k r)
  have a (i : ℕ) (hi : i < L) (j : ℕ) (hj : j < L) : mark i j ≤ A :=
    (Finset.le_sup (f:=mark i) (mem_range.mpr hj)).trans
      (Finset.le_sup (f:=fun i => (range L).sup (mark i)) (mem_range.mpr hi))
  have c (t : ℕ) (ht : t ≤ n) : k r t ≤ C := Finset.le_sup (f:=k r) (mem_range.mpr (Nat.lt_succ_of_le ht))
  refine ⟨1+6*(A+C*(A+1)),by omega,(Nat.coprime_add_mul_left_right ..).mpr
      (Nat.coprime_one_right _),?_,?_⟩
  · intro i hi j hj; have := a i hi j hj; omega
  · intro t ht i hi j hj
    have w : k r t * (mark i j+1) ≤ C * (A+1) := Nat.mul_le_mul (c t ht) (Nat.succ_le_succ (a i hi j hj))
    omega

variable [NeZero m] [NeZero h]

noncomputable def level (m h L : ℕ) [NeZero m] [NeZero h] (t : ℕ) : Finset (Coord m h) := by
  classical
  exact univ.filter (fun x => x.2.val < 2^t ∧ ∃ i < L, ∃ j < L,
    (↑(k r t*(mark i j+1)):ZMod m) = x.1)

theorem on_level {x : Coord m h} {t : ℕ} :
    x ∈ level r m h L t ↔ x.2.val < 2^t ∧ ∃ i < L, ∃ j < L,
       (↑(k r t*(mark i j+1)):ZMod m) = x.1 := by
  classical
  simp [level]

theorem first_layer (x : Coord m h) (hx : x ∈ startSet m h L) :
    tau m h 1 x ∈ level r m h L 0 := by
  obtain ⟨hx,hz⟩ := mem_product.mp hx
  obtain ⟨u,hu,v,hv,eq⟩ := mem_board.mp hx
  simp only [Nat.zero_add] at eq
  rw [tau_apply]
  refine (on_level r).mpr ⟨?_,u,hu,v,hv,?_⟩
  · simp [mem_singleton.mp hz]
  · simp [k,r.u0,r.v0,code,eq]

theorem from_level (fits : FitsMod r m n L) {t : ℕ} (ht : t ≤ n) {p : ℕ}
    (lo : 2 ≤ p) (hi : p ≤ 3) {x : Coord m h} {j : Fin p}
    (hx : x ∈ level r m h L t) (hj : x ∈ residue m h p j) : k r t % p = j.val := by
  obtain ⟨_,i,h1,b,h2,e⟩ := (on_level r).mp hx
  have s := mem_res.mp hj
  rwa [← e,ZMod.val_natCast_of_lt (fits t ht i h1 b h2),congruent lo hi] at s

variable (cop : Nat.Coprime 6 m) (odd : Nat.Coprime 2 h) (size : 2^n ≤ h)

omit [NeZero m] [NeZero h] in
theorem part_two (a : Action) (z : Bool) (x : Coord m h) :
    (gen cop odd a z x).2 = memory odd z x.2 := rfl

include size in
theorem next_layer {t : ℕ} (ht : t < n) {a : Action}
    (mv : Shifted a (r.u t) (r.v t) (r.u (t+1)) (r.v (t+1))) (z : Bool)
    {x : Coord m h} (hx : x ∈ level r m h L t) :
    gen cop odd a z x ∈ level r m h L (t+1) := by
  obtain ⟨w,i,hi,j,hj,eq⟩ := (on_level r).mp hx
  refine (on_level r).mpr ⟨?_,i,hi,j,hj,?_⟩
  · rw [part_two]
    obtain ⟨eq',le⟩ := append odd z x.2 w ((Nat.pow_le_pow_right (by decide) ht).trans size)
    rwa [eq']
  · rw [gen_apply]
    change _ = (rate cop a:ZMod m)*x.1
    rw [← eq,k,k,Nat.cast_mul,Nat.cast_mul,← mul_assoc,rate_step cop mv]

include size in
theorem distinct {t u : ℕ} (ht : t < n) (hu : u < n) (a : Action) {x y : Coord m h}
    (hx : x ∈ level r m h L t) (hy : y ∈ level r m h L u) :
    gen cop odd a false x ≠ gen cop odd a true y := by
  intro e
  have p := congrArg (fun z => z.2.val) e
  dsimp only at p
  have f := (append odd false x.2 ((on_level r).mp hx).1
    ((Nat.pow_le_pow_right (by decide) ht).trans size)).1
  have g := (append odd true y.2 ((on_level r).mp hy).1
    ((Nat.pow_le_pow_right (by decide) hu).trans size)).1
  rw [part_two,part_two,f,g] at p
  simp [bit] at p
  omega

noncomputable def orbit (fits : FitsMod r m n L) :
    Orbit (clock cop odd L) r n where
  layer := level r m h L
  tags := fun _ ht _ lo hi _ _ hx hj => from_level r fits ht.le lo hi hx hj
  follows := fun _ ht _ mv z _ hx => next_layer r cop odd size ht mv z hx
  sep := fun _ ht _ hu a _ hx _ hy => distinct r cop odd size ht hu a hx hy

end Bag.Rank
