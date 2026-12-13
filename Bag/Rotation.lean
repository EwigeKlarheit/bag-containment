import Bag.Markers

namespace Bag.Rank
open Start Finset
variable {m h l L p : ℕ}

theorem divides6 (lo : 2 ≤ p) (hi : p ≤ 3) : p ∣ 6 := by
  rcases (show p=2 ∨ p=3 by omega) with rfl|rfl <;> decide

theorem multiple (lo : 2 ≤ p) (hi : p ≤ 3) (u v : ℕ) : mark u v % p = 0 :=
  Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (divides6 lo hi) _)

theorem congruent (lo : 2 ≤ p) (hi : p ≤ 3) (k u v : ℕ) :
    k * (mark u v + 1) % p = k % p := by
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mod,Nat.mul_mod,multiple lo hi]
  simp

variable [NeZero m] [NeZero h]
def residue (m h : ℕ) [NeZero m] [NeZero h] (p : ℕ) (j : Fin p) : Finset (Coord m h) :=
  univ.filter (fun x => x.1.val % p = j.val)

theorem mem_res {x : Coord m h} {j : Fin p} :
    x ∈ residue m h p j ↔ x.1.val % p = j.val := by simp [residue]

theorem marker_res (wide : Wide m L) (lo : 2 ≤ p) (hi : p ≤ 3) :
    marker m h L ⊆ residue m h p ⟨0,by omega⟩ := by
  rintro ⟨x,w⟩ hx
  obtain ⟨u,hu,v,hv,e⟩ := mem_board.mp (mem_product.mp hx).1
  simp only [Nat.zero_add] at e
  apply mem_res.mpr
  dsimp only at e ⊢
  rw [← e,ZMod.val_natCast_of_lt (wide u hu v hv)]
  exact multiple lo hi u v

theorem rotate (m h l : ℕ) [NeZero m] [NeZero h] (j : Fin p) :
    Damage (tau m h 1) (residue m h p j) (residue m h p (succR j)) (budget h l) := by
  let U := residue m h p j
  let bad := ({((m-1:ℕ):ZMod m)} : Finset (ZMod m)) ×ˢ (univ:Finset (ZMod h))
  refine ⟨U \ bad,sdiff_subset,?_,?_⟩
  · intro x hx
    obtain ⟨xin,xf⟩ := mem_sdiff.mp hx
    have off : x.1.val ≠ m-1 := by
      intro eq
      apply xf
      refine mem_product.mpr ⟨mem_singleton.mpr ?_,mem_univ _⟩
      rw [← eq,ZMod.natCast_zmod_val]
    have lt : x.1.val+1 < m := by have := ZMod.val_lt x.1; omega
    apply mem_res.mpr
    have cast : x.1 + (↑(1:ℕ):ZMod m) = ((x.1.val+1:ℕ):ZMod m) := by
      rw [Nat.cast_add,ZMod.natCast_zmod_val]
    rw [tau_apply]
    change (x.1 + (↑(1:ℕ):ZMod m)).val % p = (j.val+1)%p
    rw [cast,ZMod.val_natCast_of_lt lt,← Nat.mod_add_mod,mem_res.mp xin]
  · have cb : bad.card = h := by simp [bad,ZMod.card]
    have le := card_le_card (show U ⊆ U ∪ bad from subset_union_left)
    rw [← card_sdiff_add_card,cb] at le
    have le' : (U.card:ℝ) ≤ ((U \ bad).card:ℝ) + (h:ℝ) := by exact_mod_cast le
    change (U.card:ℝ) - ((U \ bad).card:ℝ) ≤ _
    unfold budget
    have extra : 0 ≤ (l:ℝ)*h := by positivity
    linarith only [le',extra]

noncomputable def clock (cop : Nat.Coprime 6 m) (odd : Nat.Coprime 2 h) (L : ℕ) :
    Clock (Coord m h) :=
  ⟨tau m h,gen cop odd,marker m h L,residue m h⟩

theorem clock_ok (cop : Nat.Coprime 6 m) (odd : Nat.Coprime 2 h) (wide : Wide m (l+1)) :
    (clock cop odd (l+1)).Ok (budget h l) :=
  ⟨by unfold budget; positivity,tau_add _ _,gen_box cop odd,
    fun _ lo hi => marker_res wide lo hi,fun _ _ _ j => rotate m h l j,
    fun a z => small_border cop odd a z wide⟩

#print axioms clock_ok
end Bag.Rank
