import Bag.EffectiveHeight

/- A new two-tag context for the multiplicity promise.  Every old atom
   gets two leading columns.  Two fresh relation symbols serve as a
   binary gate L and a unary weight E.  No inequalities or constants
   are added to the queries. -/
namespace Bag.Effective.Sel
open Raw Marked Finset
open scoped Classical
noncomputable section

variable {R D P V : Type} {a : R → Type}

def ar (a : R → Type) : (Bool ⊕ R) → Type
  | .inl false => Bool
  | .inl true => Unit
  | .inr r => Bool ⊕ a r

instance [∀ r, Fintype (a r)] (r : Bool ⊕ R) : Fintype (ar a r) := by
  rcases r with (_|_)|r
  · exact inferInstanceAs (Fintype Bool)
  · exact inferInstanceAs (Fintype Unit)
  · exact inferInstanceAs (Fintype (Bool ⊕ a r))

def extend (t b : P) (x : Atom a V) : Atom (ar a) (P ⊕ V) :=
  ⟨.inr x.sym,Sum.elim (Sum.inl ∘ two t b) (Sum.inr ∘ x.args)⟩

def copy (t b : P) (q : CQ a) : Open (ar a) P where
  Y := q.V
  body := q.body.map (extend t b)

def gate (t b : P) : Open (ar a) P where
  Y := Empty
  body := [⟨.inl false,Sum.inl ∘ two t b⟩,⟨.inl true,fun _ => Sum.inl b⟩]

def weight (t : P) : Open (ar a) P where
  Y := Empty
  body := [⟨.inl true,fun _ => Sum.inl t⟩]

variable (q p : CQ a)
def common (t b : P) := ((gate t b).join (copy b b p)).join (copy t t q)

def Q := (((common q p false true).join (weight false)).join (copy false true q)).close

def P' :=
  let t := some false
  let b := some true
  ((((common q p t b).join (weight none)).join (copy none b p)).join
    ((copy t none q).power 2)).close

structure Data (a : R → Type) (D : Type) where
  L : D → D → ℕ
  E : D → ℕ
  S : D → D → Input a D

def feed (m : Data a D) : Input (ar a) D
  | .inl false => fun x => m.L (x false) (x true)
  | .inl true => fun x => m.E (x ())
  | .inr r => fun x => m.S (x (.inl false)) (x (.inl true)) r (fun i => x (.inr i))

def decode (d : Input (ar a) D) : Data a D where
  L t b := d (.inl false) (two t b)
  E t := d (.inl true) (fun _ => t)
  S t b r x := d (.inr r) (Sum.elim (two t b) x)

theorem feed_decode (d : Input (ar a) D) : feed (decode d) = d := by
  funext r x
  rcases r with (_|_)|r
  · exact congrArg (d (.inl false)) (two_eta x)
  · change d (.inl true) (fun _ => x ()) = d (.inl true) x
    congr 1
  · change d (.inr r) (Sum.elim (two (x (.inl false)) (x (.inl true)))
      (fun i => x (.inr i))) = d (.inr r) x
    congr 1; funext i; rcases i with (_|_)|_ <;> rfl

variable (m : Data a D) (x : P → D) [Fintype D]

def C (t b : D) := m.L t b * m.E b * p.eval (m.S b b) * q.eval (m.S t t)

theorem eval_copy (t b : P) :
    (copy t b q).eval (feed m) x = q.eval (m.S (x t) (x b)) := by
  let e : ((copy t b q).Y → D) ≃ (q.V → D) := Equiv.refl _
  refine Fintype.sum_equiv e (fun y => Body.wt (copy t b q).body (feed m) (Sum.elim x y))
    (Body.wt q.body (m.S (x t) (x b))) (fun y => ?_)
  change Body.wt (q.body.map (extend t b)) (feed m) (Sum.elim x y) =
    Body.wt q.body (m.S (x t) (x b)) y
  rw [Body.wt,Body.wt,List.map_map]
  rfl

theorem eval_gate (t b : P) :
    (gate t b).eval (feed m) x = m.L (x t) (x b) * m.E (x b) := by
  letI : IsEmpty (gate (a:=a) t b).Y := inferInstanceAs (IsEmpty Empty)
  rw [Open.eval,Fintype.sum_unique]
  change m.L (x t) (x b) * (m.E (x b) * 1) = _
  rw [mul_one]

theorem eval_weight (t : P) : (weight t).eval (feed m) x = m.E (x t) := by
  letI : IsEmpty (weight (a:=a) t).Y := inferInstanceAs (IsEmpty Empty)
  rw [Open.eval,Fintype.sum_unique]; exact mul_one _

theorem eval_common (t b : P) : (common q p t b).eval (feed m) x = C q p m (x t) (x b) := by
  rw [common,Open.eval_join,Open.eval_join,eval_gate,eval_copy,eval_copy]; rfl

def three (t b z : D) : Option Bool → D
  | some false => t
  | some true => b
  | none => z

omit [Fintype D] in
theorem three_eta (u : Option Bool → D) : three (u (some false)) (u (some true)) (u none) = u := by
  funext i
  rcases i with _|(_|_) <;> rfl

local instance pairEq : DecidableEq Bool := fun x y => Classical.propDecidable (x = y)
local instance tripleEq : DecidableEq (Option Bool) := fun x y => Classical.propDecidable (x = y)

theorem three_sum (g : (Option Bool → D) → ℕ) :
    (∑ x, g x) = ∑ t, ∑ b, ∑ z, g (three t b z) := by
  let f := fun tbz : D × D × D => g (three tbz.1 tbz.2.1 tbz.2.2)
  let e : (Option Bool → D) ≃ D × D × D :=
    ⟨fun u => (u (some false),u (some true),u none),
      fun a => three a.1 a.2.1 a.2.2,three_eta,fun _ => rfl⟩
  refine (Fintype.sum_equiv e g f (fun y => congrArg g (three_eta y).symm)).trans ?_
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl (fun t _ => Fintype.sum_prod_type _)

theorem eval_Q :
    (Q q p).eval (feed m) = ∑ t, ∑ b, C q p m t b * m.E t * q.eval (m.S t b) := by
  rw [Q,Open.eval_close,two_sum]
  refine sum_congr rfl (fun t _ => sum_congr rfl (fun b _ => ?_))
  rw [Open.eval_join,Open.eval_join,eval_common,eval_weight,eval_copy]
  rfl

theorem eval_P :
    (P' q p).eval (feed m) = ∑ t, ∑ b, ∑ z,
      C q p m t b * m.E z * p.eval (m.S z b) * q.eval (m.S t z)^2 := by
  unfold P'
  dsimp only
  rw [Open.eval_close,three_sum]
  refine sum_congr rfl (fun t _ => sum_congr rfl (fun b _ => sum_congr rfl (fun z _ => ?_)))
  rw [Open.eval_join,Open.eval_join,Open.eval_join,Open.eval_power,eval_common,eval_weight,
    eval_copy,eval_copy]
  rfl

#print axioms eval_Q
#print axioms eval_P
end
end Bag.Effective.Sel
