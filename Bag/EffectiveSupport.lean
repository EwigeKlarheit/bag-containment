import Bag.EffectiveGraphHeight

/- Restricting to elements appearing in positive tuples preserves all
   safe queries, including on an empty active domain. -/
namespace Bag.Effective.Flat
open Raw Raw.Corridor Finset
open scoped Classical
noncomputable section
variable {D R : Type} {a : R → Type} [Fintype R] [∀ r, Fintype (a r)]

section fin
variable [Fintype D] (d : Input a D)

abbrev Ground {R : Type} (a : R → Type) (D : Type) := Σ r, a r → D

def support : Finset (Ground a D) := univ.filter fun z => d z.1 z.2 ≠ 0
def total : ℕ := ∑ z : Ground a D, d z.1 z.2
def active : Finset D := (support d).biUnion fun z => univ.image z.2

def shrink : Input a ↥(active d) := fun r f => d r (Subtype.val ∘ f)

theorem supports : Gadget.Realizes Subtype.val (shrink d) d := by
  refine ⟨Subtype.val_injective,fun _ _ => rfl,?_⟩
  intro r x h i
  have m : x i ∈ active d := mem_biUnion.mpr
    ⟨⟨r,x⟩,mem_filter.mpr ⟨mem_univ _,h⟩,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  exact ⟨⟨x i,m⟩,rfl⟩

theorem support_total : (support d).card ≤ total d := by
  change (support d).card ≤ ∑ z : Ground a D, d z.1 z.2
  calc
    _ = ∑ _z ∈ support d, (1 : ℕ) := by simp
    _ ≤ ∑ z ∈ support d, d z.1 z.2 := sum_le_sum (fun _ h => Nat.one_le_iff_ne_zero.mpr
      (mem_filter.mp h).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem active_le (k : ℕ) (h : ∀ r, Fintype.card (a r) ≤ k) :
    Fintype.card ↥(active d) ≤ (support d).card * k := by
  rw [Fintype.card_coe]
  apply card_biUnion_le_card_mul
  intro z _
  exact card_image_le.trans (by rw [card_univ]; exact h _)
end fin

def Rich (n : ℕ) (w : Pair) := Heavy n w ∧
  ∀ (s : Bool) (u : Trial), count s w.1 w.2.2 u < count s w.1 w.2.1 u →
    let y := decoded bin s (Equiv.refl (Fin u.1)) u.2.2
    n < (support y).card ∧ n < total y

theorem card_of_heavy (s : Schema a) (q p : CQ a) (x : Names q.V) (y : Names p.V) (n : ℕ)
    (h : Heavy n (0,code s q x,code s p y)) [Fintype D] (d : Input a D)
    (h' : p.eval d < q.eval d) : n < Fintype.card D := by
  let e := Fintype.equivFin D
  obtain ⟨w,rfl⟩ := encode_db s false e d (by simp)
  rw [← count_code s false q x e,← count_code s false p y e] at h'
  exact h.2 false _ h'

theorem rich_of_heavy (g n : ℕ) (w : Pair) (h : DirectedPair g w)
    (k : Heavy (n*2) w) : Rich n w := by
  obtain ⟨q,p,⟨x,y,rfl⟩,hq,hp⟩ := h
  refine ⟨⟨k.1,fun s u e => lt_of_le_of_lt (by omega) (k.2 s u e)⟩,?_⟩
  rintro s ⟨j,l,z⟩ e
  change count s 0 (code bin p y) (j,l,z) < count s 0 (code bin q x) (j,l,z) at e
  by_cases h : l = []
  · subst l
    let d := decoded bin s (Equiv.refl (Fin j)) z
    rw [count_code bin _ p y (Equiv.refl _),count_code bin _ q x (Equiv.refl _),
      ← Gadget.exact_count _ hp.safe (supports d),← Gadget.exact_count _ hq.safe (supports d)] at e
    have b := (card_of_heavy bin q p x y _ k (shrink d) e).trans_le
      (active_le d 2 (by intro r; exact le_of_eq Fintype.card_bool))
    have lt : n < (support d).card := by omega
    exact ⟨lt,lt.trans_le (support_total d)⟩
  · rw [empty_count bin s p y (j,l,z) h,empty_count bin s q x (j,l,z) h] at e
    exact (lt_irrefl _ e).elim

theorem no_binary_witness_bound (g : ℕ) (f : Pair → ℕ) (hf : Computable f) :
    ∃ w, DirectedPair g w ∧ Rich (f w) w := by
  obtain ⟨w,h,k⟩ := no_binary_bound g (fun z => f z * 2) (by
    simpa [Nat.mul_two] using (Primrec.nat_add.to_comp.comp hf hf))
  exact ⟨w,h,rich_of_heavy _ _ _ h k⟩

#print axioms supports
#print axioms rich_of_heavy
#print axioms no_binary_witness_bound
end
end Bag.Effective.Flat
