import Bag.EffectiveJHom

namespace Bag.Effective.Flat
open J Raw.Corridor FiniteSearch
open scoped Classical
noncomputable section

def Legal (u : Trial) :=
  ∀ x < u.1, ∀ y < u.1,
    read true u.2.2 (0,[x,y]) = read true u.2.2 (0,[y,x]) ∧
    (x ≠ y ∨ read true u.2.2 (0,[x,y]) = 0)

def Compared (w : Pair) : Prop :=
  ∀ u, Legal u → count true w.1 w.2.1 u ≤ count true w.1 w.2.2 u

theorem finite_check {B : Type} [Primcodable B] {R : ℕ → B → Prop}
    (h : PrimrecRel R) {f : B → ℕ} (hf : Primrec f) :
    PrimrecPred fun b => ∀ i < f b, R i b :=
  (h.forall_mem_list.comp (Primrec.list_range.comp hf) Primrec.id).of_eq (by simp)

theorem pr_legal : PrimrecPred Legal := by
  have step : PrimrecRel (fun y (a : ℕ × Trial) =>
      read true a.2.2.2 (0,[a.1,y]) = read true a.2.2.2 (0,[y,a.1]) ∧
      (a.1 ≠ y ∨ read true a.2.2.2 (0,[a.1,y]) = 0)) := by
    have x : Primrec (fun a : ℕ × ℕ × Trial => a.2.1) := Primrec.fst.comp Primrec.snd
    have y : Primrec (fun a : ℕ × ℕ × Trial => a.1) := Primrec.fst
    have d : Primrec (fun a : ℕ × ℕ × Trial => a.2.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have l := (pr_read true).comp d ((Primrec.const 0).pair
      (Primrec.list_cons.comp x (Primrec.list_cons.comp y (.const []))))
    have r := (pr_read true).comp d ((Primrec.const 0).pair
      (Primrec.list_cons.comp y (Primrec.list_cons.comp x (.const []))))
    exact (Primrec.eq.comp l r).and ((Primrec.eq.comp x y).not.or (Primrec.eq.comp l (.const 0)))
  have node : PrimrecRel (fun x (u : Trial) => ∀ y < u.1,
      read true u.2.2 (0,[x,y]) = read true u.2.2 (0,[y,x]) ∧
      (x ≠ y ∨ read true u.2.2 (0,[x,y]) = 0)) :=
    finite_check step (Primrec.fst.comp Primrec.snd)
  exact finite_check node Primrec.fst

set_option maxHeartbeats 1000000 in
theorem compared_RE : REPred (fun w => ¬ Compared w) := by
  have p := pr_count true
  have x : Primrec (fun a : Pair × Trial => a.1.1) := Primrec.fst.comp Primrec.fst
  have y : Primrec (fun a : Pair × Trial => a.1.2) := Primrec.snd.comp Primrec.fst
  have t : PrimrecRel (fun w : Pair => fun u : Trial =>
      Legal u ∧ count true w.1 w.2.2 u < count true w.1 w.2.1 u) :=
    (pr_legal.comp Primrec.snd).and (Primrec.nat_lt.comp
      (p.comp (x.pair ((Primrec.snd.comp y).pair Primrec.snd)))
      (p.comp (x.pair ((Primrec.fst.comp y).pair Primrec.snd))))
  exact (exists_re t).of_eq (fun w => by simp [Compared])

#print axioms pr_legal
#print axioms compared_RE
end
end Bag.Effective.Flat
