import Bag.Arithmetic

namespace Bag.Rank
open Start Finset

variable {m h l L : ℕ}
def mark (u v : ℕ) := 6 * code u v
def Wide (m L : ℕ) := ∀ u < L, ∀ v < L, mark u v < m
def board (m r s L : ℕ) : Finset (ZMod m) :=
  ((range L) ×ˢ (range L)).image (fun p => (mark (r+p.1) (s+p.2) : ZMod m))

theorem mem_board {x : ZMod m} {r s : ℕ} :
    x ∈ board m r s L ↔ ∃ u < L, ∃ v < L, (mark (r+u) (s+v) : ZMod m) = x := by
  simp [board]
  aesop

theorem board_sub {r s : ℕ} (h : r+l ≤ L) (k : s+l ≤ L) :
    board m r s l ⊆ board m 0 0 L := by
  intro x hx
  obtain ⟨u,hu,v,hv,eq⟩ := mem_board.mp hx
  exact mem_board.mpr ⟨r+u,by omega,s+v,by omega,by simpa using eq⟩

theorem board_size (wide : Wide m L) {r s : ℕ} (a : r+l ≤ L) (b : s+l ≤ L) :
    (board m r s l).card = l*l := by
  unfold board
  rw [card_image_of_injOn,card_product,card_range]
  rintro ⟨u,v⟩ hu ⟨p,q⟩ hp e
  simp only [mem_coe,mem_product,mem_range] at hu hp
  have eq := congrArg ZMod.val e
  dsimp only at eq
  rw [ZMod.val_natCast_of_lt (wide _ (by omega) _ (by omega)),
    ZMod.val_natCast_of_lt (wide _ (by omega) _ (by omega))] at eq
  obtain ⟨i,j⟩ := unique_code (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) eq)
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem rate_mark (cop : Nat.Coprime 6 m) (a : Action) (u v : ℕ) :
    (rate cop a : ZMod m) * (mark (a.u₀+u) (a.v₀+v) : ZMod m) =
      (mark (a.u₁+u) (a.v₁+v) : ZMod m) := by
  simp only [mark,Nat.cast_mul]
  rw [mul_left_comm,rate_step cop (show Shifted a _ _ (a.u₁+u) (a.v₁+v) from ⟨u,v,rfl,rfl,rfl,rfl⟩)]

theorem transport_board (cop : Nat.Coprime 6 m) (a : Action) {x : ZMod m}
    (hx : x ∈ board m a.u₀ a.v₀ l) :
    (rate cop a:ZMod m)*x ∈ board m a.u₁ a.v₁ l := by
  obtain ⟨u,h,v,k,rfl⟩ := mem_board.mp hx
  exact mem_board.mpr ⟨u,h,v,k,(rate_mark cop a u v).symm⟩

variable [NeZero m] [NeZero h]

def marker (m h L : ℕ) [NeZero h] : Finset (Coord m h) := board m 0 0 L ×ˢ univ
def startSet (m h L : ℕ) : Finset (Coord m h) := board m 0 0 L ×ˢ {0}
def budget (h l : ℕ) := (2*(l:ℝ)+1)*(h:ℝ)

omit [NeZero m] [NeZero h] in
theorem start_size (wide : Wide m L) : (startSet m h L).card = L*L := by
  simp only [startSet,card_product,board_size wide (Nat.zero_add L).le (Nat.zero_add L).le,
    card_singleton,mul_one]

omit [NeZero m] in
theorem start_le : startSet m h L ⊆ marker m h L :=
  fun _ hx => mem_product.mpr ⟨(mem_product.mp hx).1,mem_univ _⟩

omit [NeZero m] in
theorem small_border (cop : Nat.Coprime 6 m) (odd : Nat.Coprime 2 h) (a : Action) (z : Bool)
    (wide : Wide m (l+1)) :
    Damage (gen cop odd a z) (marker m h (l+1)) (marker m h (l+1)) (budget h l) := by
  have ⟨e,f,g,_⟩ := offset a
  have r : a.u₀+l ≤ l+1 := by omega
  have s : a.v₀+l ≤ l+1 := by omega
  refine ⟨board m a.u₀ a.v₀ l ×ˢ (univ:Finset (ZMod h)),?_,?_,?_⟩
  · intro x hx; exact mem_product.mpr ⟨board_sub r s (mem_product.mp hx).1,mem_univ _⟩
  · intro x hx
    rw [gen_apply]
    exact mem_product.mpr ⟨board_sub (by omega) (by omega)
      (transport_board cop a (mem_product.mp hx).1),mem_univ _⟩
  · rw [marker,card_product,card_product,board_size wide r s,board_size wide
      (Nat.zero_add _).le (Nat.zero_add _).le,card_univ,ZMod.card]
    unfold budget
    push_cast; exact le_of_eq (by ring)

end Bag.Rank
