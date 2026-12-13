import Bag.MarkedRaw

/- The interpretation is onto all raw input databases, including arbitrary
   multiplicities. In particular no constraint forces the tags to differ. -/
namespace Bag.Raw.Marked
open Form Finset
open scoped Classical
noncomputable section
variable {I D V : Type}

def two (t b : D) : Bool → D
  | false => t
  | true => b

theorem two_eta (x : Bool → D) : two (x false) (x true) = x := by
  funext i; cases i <;> rfl

def feed (m : MarkDB I D) : Input (ar (I:=I)) D
  | .inl false => fun x => m.L (x false) (x true)
  | .inl true => fun x => m.F (x ())
  | .inr none => fun x => m.A (x (.inl ())) (fun i => x (.inr i))
  | .inr (some S) => m.B S

def decode (d : Input (ar (I:=I)) D) : MarkDB I D where
  A t x := d (.inr none) (Sum.elim (fun _ => t) x)
  B S := d (.inr (some S))
  L t b := d (.inl false) (two t b)
  F r := d (.inl true) (fun _ => r)

theorem feed_decode (d : Input (ar (I:=I)) D) : feed (decode d) = d := by
  funext r x
  rcases r with (_|_)|(_|S)
  · exact congrArg (d (.inl false)) (two_eta x)
  · change d (.inl true) (fun _ => x ()) = d (.inl true) x
    congr 1
  · change d (.inr none) (Sum.elim (fun _ => x (.inl ())) (fun i => x (.inr i))) = d (.inr none) x
    congr 1; funext i; cases i <;> rfl
  · rfl

theorem decode_feed (m : MarkDB I D) : decode (feed m) = m := rfl

theorem feed_set (m : MarkDB I D) : IsSet (feed m) ↔ m.IsSet := by
  constructor
  · intro h
    exact ⟨fun t x => h (.inr none) (Sum.elim (fun _ => t) x),
      fun S => h (.inr (some S)),fun t b => h (.inl false) (two t b),
      fun r => h (.inl true) (fun _ => r)⟩
  · rintro ⟨a,b,l,g⟩ r x
    rcases r with (_|_)|(_|S)
    · exact l _ _
    · exact g _
    · exact a _ _
    · exact b _ _

variable (m : MarkDB I D) (x : Bool → D)

theorem tag_weight (y : V → D) (a : Atom (Raw.ar (I:=I)) V) :
    feed m (tagAtom a).sym (Sum.elim x y ∘ (tagAtom a).args) =
      Raw.feed (m.slice (x false)) a.sym (y ∘ a.args) := by
  rcases a with ⟨_|S,f⟩ <;> rfl

variable [Fintype D]

theorem eval_tagged (q : CQ (Raw.ar (I:=I))) :
    (tagged q).eval (feed m) x = q.eval (Raw.feed (m.slice (x false))) := by
  let e : ((tagged q).Y → D) ≃ (q.V → D) := Equiv.refl _
  refine Fintype.sum_equiv e (fun y => Body.wt (tagged q).body (feed m) (Sum.elim x y))
    (Body.wt q.body (Raw.feed (m.slice (x false)))) (fun y => ?_)
  change Body.wt (q.body.map tagAtom) (feed m) (Sum.elim x y) =
    Body.wt q.body (Raw.feed (m.slice (x false))) y
  rw [Body.wt,Body.wt,List.map_map]
  exact congrArg List.prod (congrArg (fun g => q.body.map g) (funext (tag_weight m x y)))

theorem eval_link : link.eval (feed m) x = m.L (x false) (x true) := by
  letI : IsEmpty (link (I:=I)).Y := inferInstanceAs (IsEmpty Empty)
  rw [Open.eval,Fintype.sum_unique]; exact mul_one _

theorem eval_unary : unary.eval (feed m) x = m.F (x false) * m.F (x true) := by
  letI : IsEmpty (unary (I:=I)).Y := inferInstanceAs (IsEmpty Empty)
  rw [Open.eval,Fintype.sum_unique]
  change m.F (x false) * (m.F (x true) * 1) = _
  rw [mul_one]

theorem eval_square : square.eval (feed m) x = m.squares := by
  let e : ((square (I:=I)).Y → D) ≃ D :=
    ⟨fun y => y (), fun r _ => r, fun _ => rfl, fun _ => rfl⟩
  refine Fintype.sum_equiv e (fun y => Body.wt square.body (feed m) (Sum.elim x y))
    (fun r => m.F r ^ 2) (fun y => ?_)
  change m.F (y ()) * (m.F (y ()) * 1) = m.F (y ()) ^ 2
  rw [mul_one,pow_two]

-- Use the same assignment enumeration as the polymorphic Open.eval_close. 
local instance tagEq : DecidableEq Bool := fun a b => Classical.propDecidable (a = b)

theorem two_sum (g : (Bool → D) → ℕ) : (∑ x, g x) = ∑ t, ∑ b, g (two t b) := by
  let f := fun tb : D × D => g (two tb.1 tb.2)
  let e : (Bool → D) ≃ D × D :=
    ⟨fun x => (x false,x true), fun tb => two tb.1 tb.2,two_eta,fun _ => rfl⟩
  exact (Fintype.sum_equiv e g f (fun y => congrArg g (two_eta y).symm)).trans
    (Fintype.sum_prod_type f)

variable [Fintype I] (F : Form I)

theorem eval_extra : extra.eval (feed m) x = m.u (x true) := by
  let e : ((extra (I:=I)).Y → D) ≃ (I → D) := Equiv.refl _
  refine Fintype.sum_equiv e (fun y => Body.wt extra.body (feed m) (Sum.elim x y))
    (m.A (x true)) (fun _ => mul_one _)

theorem left_eval : (left F).eval (feed m) = F.markLeft m := by
  rw [left,Open.eval_close,markLeft]
  rw [two_sum]
  refine sum_congr rfl (fun t _ => sum_congr rfl (fun b _ => ?_))
  rw [Open.eval_join,Open.eval_join,Open.eval_join,eval_link,eval_extra,eval_unary,
    eval_tagged,Raw.left_eval]
  simp only [two,mul_assoc]

theorem right_eval : (right F).eval (feed m) = F.markRight m := by
  rw [right,Open.eval_close,markRight]
  rw [two_sum]
  refine sum_congr rfl (fun t _ => sum_congr rfl (fun b _ => ?_))
  rw [Open.eval_join,Open.eval_join,Open.eval_join,Open.eval_join,Open.eval_power,
    eval_link,eval_extra,eval_square,eval_tagged,Raw.right_eval]
  rfl

#print axioms feed_decode
#print axioms left_eval
#print axioms right_eval
end
end Bag.Raw.Marked
