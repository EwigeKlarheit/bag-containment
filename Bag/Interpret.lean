import Bag.Expressions
namespace Bag.Expand
open Form Finset
open scoped Classical
noncomputable section
variable {I σ : Type} {s : Sample} {p : ℕ}

def Agrees (x : I → s.Var) (T : Form I) (v : Charge) := score x T = v.val

namespace Agrees
variable {x : I → s.Var}

theorem add {a b : Form I} {v w : Charge}
    (f : Agrees x a v) (g : Agrees x b w) : Agrees x (a ⊞ₑ b) (Charge.plus v w) :=
  (score_add ..).trans (congrArg₂ (·+·) f g)

theorem sum [Fintype σ] {a : σ → Form I} {b : σ → Charge}
    (h : ∀ i, Agrees x (a i) (b i)) : Agrees x (addAll a) (Charge.all b) :=
  (score_sum ..).trans (Finset.sum_congr rfl (fun i _ => h i))

theorem guard {p : Prop} [Decidable p] {a : Form I} {b : Charge} (f : Agrees x a b) :
    Agrees x (check p a) (Charge.when' p b) := by
  change score x _ = if p then b.val else 0
  rw [score_check,show score x a = b.val from f]

theorem pairs {a : Ix → Ix → Form I} {b : Ix → Ix → Charge}
    (e : ∀ i j, Agrees x (a i j) (b i j)) : Agrees x (pair a) (Charge.pairs b) :=
  sum (fun i => sum (fun j => guard (e i j)))

theorem triples {a : Ix → Ix → Ix → Form I} {b : Ix → Ix → Ix → Charge}
    (e : ∀ i j k, Agrees x (a i j k) (b i j k)) : Agrees x (triple a) (Charge.triples b) :=
  sum (fun i => sum (fun j => sum (fun k => guard (guard (guard (e i j k))))))

theorem quads {a : Ix → Ix → Ix → Ix → Form I} {b : Ix → Ix → Ix → Ix → Charge}
    (e : ∀ i j k l, Agrees x (a i j k l) (b i j k l)) :
    Agrees x (quad a) (Charge.quads b) := by
  unfold quad Charge.quads
  apply sum; intro i; apply sum; intro j; apply sum; intro k; apply sum; intro l
  apply guard; apply guard; apply guard; apply guard; apply guard; apply guard
  exact e i j k l

variable (x : I → s.Var)
theorem cond (a b : I) : Agrees x (c a {b}) (Charge.cond (x a) (x b)) := by
  change score x _ = C _ _
  simp only [c,score_add,score_neg,score_piece,sup_insert,sup_singleton,C,sub_eq_add_neg]

theorem cond₂ (a b d : I) : Agrees x (c a {b,d}) (Charge.cond (x a) (x b ⊔ x d)) := by
  change score x _ = C _ _
  simp only [c,score_add,score_neg,score_piece,sup_insert,sup_singleton,C,sub_eq_add_neg]

theorem cond₃ (a b d e : I) :
    Agrees x (c a {b,d,e}) (Charge.cond (x a) (x b ⊔ (x d ⊔ x e))) := by
  change score x _ = C _ _
  simp only [c,score_add,score_neg,score_piece,sup_insert,sup_singleton,C,sub_eq_add_neg]

theorem mutual_info (a b : I) : Agrees x (mi a b) (Charge.mi (x a) (x b)) := by
  change score x _ = Bag.I _ _
  simp only [mi,score_add,score_neg,score_piece,sup_insert,sup_singleton,Bag.I]
  ring

theorem conditional_info (a b t : I) : Agrees x (cm a b t) (Charge.cm (x a) (x b) (x t)) := by
  change score x _ = J _ _ _
  simp only [cm,score_add,score_neg,score_piece,sup_insert,sup_singleton,J,sup_assoc]
  ring

theorem total (u : Ix → I) : Agrees x (tc u) (Charge.tc (fun i => x (u i))) := by
  change score x _ = (∑ i, H (x (u i))) - H (univ.sup (fun i => x (u i)))
  simp only [tc,score_add,score_sum,score_piece,sup_singleton,score_neg,sup_image,sub_eq_add_neg]
  rfl

theorem moves (A : Arr I) (Y Z : Ix → I) :
    Agrees x (move A Y Z) (moveCost (fun i j => x (A i j)) (fun i => x (Y i)) (fun i => x (Z i))) := by
  apply pairs; intro i j; exact cond₂ x _ _ _

variable (l : Labels I)
theorem good (A : Arr I) : Agrees x (quality l A) ((l.map x).quality (fun i j => x (A i j))) := by
  apply add
  · apply pairs; intro i j
    apply add; exact cond₂ x _ _ _
    apply add; exact cond₂ x _ _ _
    apply add; exact cond₂ x _ _ _
    apply add; exact mutual_info x _ _
    exact mutual_info x _ _
  · apply triples; intro i j k
    apply add <;> exact cond₂ x _ _ _

theorem beginning : Agrees x (origin l) (l.map x).origin := by
  apply add; exact total x l.x
  apply add; exact good x l (sym l)
  apply add; exact good x l l.T
  apply add; exact good x l l.T₂
  apply add; exact good x l l.T₃
  apply add
  · apply triples; intro i j k; exact cond₂ x _ _ _
  · apply quads; intro i j k m; exact cond₃ x _ _ _ _

theorem loc (V : Ix → I) : Agrees x (localCost l V) ((l.map x).localCost (fun i => x (V i))) := by
  apply sum; intro i; exact cond x _ _

theorem readout (D : Fin p → Ix → I) (pos : 0 < p) :
    Agrees x (readCost l D pos) ((l.map x).readCost (fun j i => x (D j i)) pos) := by
  apply add
  · apply sum; intro j; exact loc x l (D j)
  · apply sum; intro i; exact cond x _ _

theorem box (a : Action) (z : Bool) : Agrees x (cross l a z) ((l.map x).cross a z) := by
  apply add; exact good x l (l.G a z)
  apply quads; intro i j k m
  cases a <;> exact cond₃ x _ _ _ _

theorem fixed : Agrees x (stable l) (l.map x).stable := by
  apply add; exact loc x l l.Z
  apply add; exact readout x l l.D₂ (by decide)
  apply add; exact readout x l l.D₃ (by decide)
  apply sum; intro a; apply sum; intro z; exact box x l a z

theorem turn_ok (D : Fin p → Ix → I) :
    Agrees x (turn l D) ((l.map x).turn (fun j i => x (D j i))) := by
  apply sum; intro j; exact moves x l.T (D j) (D (succR j))

theorem boundary : Agrees x (border l) (l.map x).border := by
  apply add; exact turn_ok x l l.D₂
  apply add; exact turn_ok x l l.D₃
  apply sum; intro a; apply sum; intro z; exact moves x (l.G a z) l.Z l.Z

theorem start : Agrees x (chip l) (l.map x).chip :=
  (beginning x l).add ((fixed x l).add (boundary x l))

variable (v : Values σ I)
theorem lane_ok (s : σ) (j z : Bool) (a : Action) (d : σ) :
    Agrees x (lane v s j z a d) ((v.map x).lane s j z a d) := by
  apply add; exact loc x v.toLabels (v.R s j z)
  apply add; exact moves x (v.G a z) (v.Y s j) (v.R s j z)
  apply sum; intro i; exact cond x _ _

theorem exit_ok (s : σ) (j : Bool) (a : Action) (d : σ) :
    Agrees x (outcome v s j a d) ((v.map x).outcome s j a d) := by
  apply add; exact loc x v.toLabels (v.Y s j)
  apply add; exact lane_ok x v s j false a d
  apply add; exact lane_ok x v s j true a d
  apply sum; intro i; exact mutual_info x _ _

theorem direct_ok (s : σ) (a : Action) (d : σ) :
    Agrees x (direct v s a d) ((v.map x).direct s a d) := by
  apply add; exact exit_ok x v s false a d
  apply sum; intro i; exact cond x _ _

theorem test_ok (s : σ) (a : Action) (d k : σ) (D : Fin p → Ix → I) :
    Agrees x (branch v s a d k D) ((v.map x).branch s a d k (fun j i => x (D j i))) := by
  apply add; exact exit_ok x v s false .stay d
  apply add; exact exit_ok x v s true a k
  apply add
  · apply sum; intro i; exact cond₂ x _ _ _
  · apply sum; intro j; apply sum; intro i
    split <;> exact conditional_info x _ _ _

theorem ins_ok (s : σ) (op : Ins σ) :
    Agrees x (instruction v s op) ((v.map x).instruction s op) := by
  cases op with
  | halt => exact score_nil _
  | stay d => exact direct_ok x v s .stay d
  | add₂ d => exact direct_ok x v s .inc₂ d
  | add₃ d => exact direct_ok x v s .inc₃ d
  | test₂ d k => exact test_ok x v s .dec₂ d k v.D₂
  | test₃ d k => exact test_ok x v s .dec₃ d k v.D₃

theorem penalty_ok [Fintype σ] (prog : σ → Ins σ) :
    score x (penalty v prog) = ((v.map x).penalty prog).val := by
  change Agrees x _ _
  apply add; exact start x v.toLabels
  apply sum; intro i
  exact (loc x v.toLabels (v.X i)).add (ins_ok x v i (prog i))

theorem signal_ok (s : σ) : score x (signal v s) = (v.map x).signal s :=
  conditional_info x (v.X s 0) (v.Z 1) (v.T 0 1)


variable [Fintype σ] (prog : σ → Ins σ) (i : σ) (k : ℕ)
theorem main_score (x : Letter (St σ) → s.Var) :
    score x (compile prog i k) =
      (k:ℝ) * (((letters _).map x).penalty (slow prog)).val - ((letters _).map x).signal (i,0) := by
  rw [compile,score]
  simp only [trim,zero_omit]
  change score x _ = _
  rw [score_add,score_times,Agrees.penalty_ok,score_neg,Agrees.signal_ok,sub_eq_add_neg]

theorem formula (x : Letter (St σ) → s.Var) :
    (compile prog i k).Good x ↔ Law prog i ((letters _).map x) (k:ℝ) := by
  rw [good_iff,main_score,sub_nonneg]; rfl

#print axioms formula

end Agrees
end
end Bag.Expand
