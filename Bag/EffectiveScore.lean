import Bag.EffectiveEncoding
import Bag.Expansion

namespace Bag.Effective
open Finset Form
open scoped Classical
noncomputable section

def decode (d : Index) (w : Sides) : Form (Col d) :=
  ⟨w.1.map (support d),w.2.map (support d)⟩

theorem decode_trim (d : Index) (w : Sides) :
    decode d (trim w) = (decode d w).trim := by
  unfold decode trim Form.trim
  simp only [keep_map]
  congr 1 <;> apply List.filter_congr <;> intro t ht <;> simp

def pack {α : Type} (f : α → Index) (F : Form α) : Sides :=
  (F.pos.map fun S => S.toList.map f, F.neg.map fun S => S.toList.map f)

/-- Only the finitely many coefficients and variable names of a *fixed*
    template are hard coded. The name of each slot may vary with the input. -/
theorem pr_pack {α : Type} {f : ℕ → α → Index} (F : Form α)
    (hf : ∀ i, Primrec (fun n => f n i)) : Primrec (fun n => pack (f n) F) :=
  (pr_fixed F.pos (fun n S => S.toList.map (f n)) (fun S => pr_fixed S.toList f hf)).pair
    (pr_fixed F.neg (fun n S => S.toList.map (f n)) (fun S => pr_fixed S.toList f hf))

variable {d : Index} {s : Sample} (x : Col d → s.Var)
def value (w : Sides) := Form.score x (decode d w)

theorem val_pack {α : Type} (f : α → Index) (F : Form α) :
    value x (pack f F) = score (x ∘ read d ∘ f) F := by
  simp only [value, decode, pack, score, evalList, List.map_map, Function.comp_def,
    support_map, sup_image]

theorem val_plus (a b : Sides) :
    value x (plus a b) = value x a + value x b := by
  simp only [value, decode, plus, List.map_append]
  exact score_add x (decode d a) (decode d b)

theorem val_swap (a : Sides) : value x (swap a) = - value x a :=
  score_neg x (decode d a)

theorem val_empty : value x ([],[]) = 0 := score_nil x

theorem val_scale (k : ℕ) (a : Sides) :
    value x (scale k a) = (k:ℝ) * value x a := by
  induction k with
  | zero => rw [show scale 0 a = ([],[]) by rfl,val_empty,Nat.cast_zero,zero_mul]
  | succ k ih =>
    rw [show scale (k+1) a = plus a (scale k a) by
          simp only [scale,List.replicate_succ,List.flatten_cons,plus],
        val_plus,ih,Nat.cast_succ,add_mul,one_mul,add_comm]

theorem val_total (n : ℕ) (f : ℕ → Sides) :
    value x (total n f) = ∑ i : Fin n, value x (f i) := by
  rw [← Finset.sum_range (fun i => value x (f i))]
  induction n with
  | zero => rw [show total 0 f = ([],[]) by rfl,val_empty,sum_range_zero]
  | succ n ih =>
    rw [show total (n+1) f = plus (total n f) (f n) by
          simp [total,List.range_succ,plus],
        val_plus,ih,sum_range_succ]

#print axioms val_pack
#print axioms val_total
end
end Bag.Effective

