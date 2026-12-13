import Bag.EffectiveSupport

/- An arity-three input can expose at most three active elements per
   positive fact, regardless of the integer multiplicity of that fact. -/
namespace Bag.Effective.Flat
open Raw
open scoped Classical
noncomputable section

variable {R : Type} {a : R → Type} [Fintype R] [∀ r, Fintype (a r)] (s : Schema a)

def Cost (n : ℕ) (w : Pair) : Prop :=
  Heavy n w ∧
  ∀ (sets : Bool) (u : Trial), count sets w.1 w.2.2 u < count sets w.1 w.2.1 u →
    let y := decoded s sets (Equiv.refl (Fin u.1)) u.2.2
    n < 3 * (support y).card ∧ n < 3 * total y

theorem cost_of_heavy (q p : CQ a) (x : Names q.V) (y : Names p.V) (n : ℕ)
    (hq : q.Safe) (hp : p.Safe) (ha : ∀ r, Fintype.card (a r) ≤ 3)
    (k : Heavy n (0,code s q x,code s p y)) : Cost s n (0,code s q x,code s p y) := by
  refine ⟨k,?_⟩
  rintro sets ⟨j,l,z⟩ e
  change count sets 0 (code s p y) (j,l,z) < count sets 0 (code s q x) (j,l,z) at e
  by_cases h : l = []
  · subst l
    let d := decoded s sets (Equiv.refl (Fin j)) z
    rw [count_code s _ p y (Equiv.refl _),count_code s _ q x (Equiv.refl _),
        ← Gadget.exact_count _ hp (supports d),← Gadget.exact_count _ hq (supports d)] at e
    have bound := (card_of_heavy s q p x y n k (shrink d) e).trans_le (active_le d 3 ha)
    rw [Nat.mul_comm] at bound
    exact ⟨bound,bound.trans_le (Nat.mul_le_mul_left 3 (support_total d))⟩
  · rw [empty_count s sets p y (j,l,z) h,empty_count s sets q x (j,l,z) h] at e
    exact (lt_irrefl _ e).elim

theorem cost_explicit {n m : ℕ} {w : Pair} (k : Cost s n w) (h : 3 * m ≤ n) :
    Heavy m w ∧
    ∀ (sets : Bool) (u : Trial), count sets w.1 w.2.2 u < count sets w.1 w.2.1 u →
      let y := decoded s sets (Equiv.refl (Fin u.1)) u.2.2
      m < (support y).card ∧ m < total y := by
  refine ⟨⟨k.1.1,fun sets u e => lt_of_le_of_lt (by omega) (k.1.2 sets u e)⟩,?_⟩
  intro sets u e
  obtain ⟨hs,ht⟩ := k.2 sets u e
  exact ⟨Nat.lt_of_mul_lt_mul_left (h.trans_lt hs),Nat.lt_of_mul_lt_mul_left (h.trans_lt ht)⟩

#print axioms cost_of_heavy
#print axioms cost_explicit
end
end Bag.Effective.Flat
