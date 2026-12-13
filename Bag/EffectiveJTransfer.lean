import Bag.EffectiveJCompare
import Bag.EffectiveGraphHeight

namespace Bag.Effective.J
open Raw Corridor
open scoped Classical
noncomputable section

variable {R A B T : Type} {a : R → Type} {n : ℕ}

theorem net_loop (s : Network A B T n) (v : Bool → Node A B T n) :
    netDB s () v ≠ 0 → v false ≠ v true := by
  intro h e
  have p : s.edge (v false) (v true) := by
    by_contra z; exact h (if_neg z)
  have r := s.directed _ _ p
  rw [e] at r
  omega

variable [Fintype R] [∀ r, Fintype (a r)]
variable (m : Layout a)

theorem transfer (q p : CQ a) (hq : q.Safe) (hp : p.Safe)
    (l : (Gadget.expand (branch m) q).Safe) (r : (Gadget.expand (branch m) p).Safe) :
    (∀ (D : Type) [Fintype D] (g : Graph D),
      (decorate (Gadget.expand (branch m) q)).eval (table g) ≤
      (decorate (Gadget.expand (branch m) p)).eval (table g)) ↔ q.Bag p := by
  constructor
  · intro law D _ d
    let s := model m d
    let b := netDB s
    have h := exact_tile b (net_loop s) (net_set s)
    specialize law _ (tile (system b (net_loop s)))
    rw [decorate,decorate,Gadget.eval_expand indicator,Gadget.eval_expand indicator,← Gadget.exact_count _ l h,
        ← Gadget.exact_count _ r h,Gadget.eval_expand,Gadget.eval_expand] at law
    rw [Gadget.exact_count _ hq (model_eq m d),Gadget.exact_count _ hp (model_eq m d)]
    exact law
  · intro law D _ g
    rw [decorate,decorate,Gadget.eval_expand,Gadget.eval_expand,Gadget.eval_expand,Gadget.eval_expand]
    exact law _ _

theorem compare_star (b : Layout (Hub.ar a)) (q p : CQ a) (hq : q.Safe) (hp : p.Safe)
    (nq : q.body ≠ []) (np : p.body ≠ []) (pq : q.Positive)
    (l : (Gadget.expand (branch b) (Hub.star q)).Safe)
    (r : (Gadget.expand (branch b) (Hub.star p)).Safe) :
    (∀ (D : Type) [Fintype D] (g : Graph D),
      (decorate (Gadget.expand (branch b) (Hub.star q))).eval (table g) ≤
      (decorate (Gadget.expand (branch b) (Hub.star p))).eval (table g)) ↔ q.Bag p :=
  (transfer b _ _ (Hub.safe _ hq nq) (Hub.safe _ hp np) l r).trans (Hub.transfer _ _ nq np pq)

#print axioms transfer
#print axioms compare_star
end
end Bag.Effective.J
