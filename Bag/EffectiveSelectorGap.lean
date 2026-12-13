import Bag.EffectiveSelector

namespace Bag.Effective.Sel
open Raw Finset
open scoped Classical
noncomputable section
variable {R D : Type} {a : R → Type} (q p : CQ a) [Fintype D]

/-- The z=t slice compares the input queries. The z=b slice forces one
    *actual fact* (the unary E weight) above the entire winning count. -/
theorem extract (d : Input (ar a) D) (bad : (P' q p).eval d < (Q q p).eval d) :
    ∃ (s : Input a D) (t : D), p.eval s < q.eval s ∧
      q.eval s < d (.inl true) (fun _ => t) := by
  let m := decode d
  have h : (P' q p).eval (feed m) < (Q q p).eval (feed m) := by
    rwa [show feed m = d from feed_decode d]
  rw [eval_Q,eval_P] at h
  obtain ⟨t,_,ht⟩ := exists_lt_of_sum_lt h
  obtain ⟨b,_,hb⟩ := exists_lt_of_sum_lt ht
  let c := C q p m t b
  let u := q.eval (m.S t b)
  let g (z : D) := c * m.E z * p.eval (m.S z b) * q.eval (m.S t z)^2
  change ∑ z, g z < c * m.E t * u at hb
  have lt (z : D) := (single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) (mem_univ z)).trans_lt hb
  have pos := (Nat.zero_le _).trans_lt hb
  have cp : 0 < m.L t b * m.E b * p.eval (m.S b b) * q.eval (m.S t t) :=
    Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right pos)
  have qt := Nat.pos_of_mul_pos_left cp
  have pb := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right cp)
  have eb := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right cp))
  refine ⟨m.S t b,t,?_,?_⟩
  · exact Nat.lt_of_mul_lt_mul_left ((Nat.le_mul_of_pos_right _ (pow_pos qt 2)).trans_lt (lt t))
  · have e : c * u ^ 2 < c * (m.E t * u) := by
      rw [← mul_assoc]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _
        ((Nat.le_mul_of_pos_right _ eb).trans (Nat.le_mul_of_pos_right _ pb))) (lt b)
    rw [sq] at e
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_left e)

theorem promise : (Q q p).SetInput (P' q p) := by
  intro D _ d hd
  by_contra! bad
  obtain ⟨s,t,h,e⟩ := extract q p d bad
  have bound := hd (.inl true) (fun _ => t)
  omega

def dummy (r : D) : Input a D := fun _ f => if f = fun _ => r then 1 else 0

theorem eval_dummy (r : D) (safe : q.Safe) : q.eval (dummy r) = 1 := by
  rw [CQ.eval,sum_eq_single (fun _ => r)]
  · apply List.prod_eq_one
    intro x h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact if_pos rfl
  · intro x _ h
    obtain ⟨v,hv⟩ := Function.ne_iff.mp h
    obtain ⟨a,ha,i,hi⟩ := safe v
    have ne : x ∘ a.args ≠ fun _ => r := by
      intro e
      apply hv
      rw [← hi]
      exact congrFun e i
    exact List.prod_eq_zero (List.mem_map.mpr ⟨a,ha,if_neg ne⟩)
  · simp

def lift (d : Input a D) (t b : D) : Data a D where
  L r s := if r = t ∧ s = b then 1 else 0
  E r := if r = t then q.eval d ^ 2 + 1 else if r = b then 1 else 0
  S r s := if r = t ∧ s = b then d else dummy b

theorem realize (d : Input a D) (t b : D) (ne : t ≠ b)
    (hq : q.Safe) (hp : p.Safe) (h : p.eval d < q.eval d) :
    (P' q p).eval (feed (lift q d t b)) < (Q q p).eval (feed (lift q d t b)) := by
  let m := lift q d t b
  have cm : C q p m t b = 1 := by
    simp [m,C,lift,ne,ne.symm,eval_dummy q _ hq,eval_dummy p _ hp]
  change (P' q p).eval (feed m) < (Q q p).eval (feed m)
  rw [eval_Q,eval_P,sum_eq_single t]
  · rw [sum_eq_single b]
    · conv_rhs => rw [sum_eq_single t (fun r _ hr => by simp [C,m,lift,hr]) (by simp),
        sum_eq_single b (fun r _ hr => by simp [C,m,lift,hr]) (by simp)]
      rw [← sum_subset (subset_univ ({t,b} : Finset D)),
        sum_insert (show t ∉ ({b} : Finset D) by simpa using ne),sum_singleton]
      · simp only [cm]
        simp [m,lift,ne,ne.symm,eval_dummy q _ hq,eval_dummy p _ hp]
        have a := Nat.mul_le_mul_left (q.eval d ^ 2 + 1) (show p.eval d + 1 ≤ q.eval d from h)
        rw [mul_add,mul_one] at a
        omega
      · intro r _ hr
        simp only [mem_insert,mem_singleton,not_or] at hr
        simp [m,lift,hr.1,hr.2]
    · intro r _ hr; simp [m,C,lift,hr]
    · simp
  · intro r _ hr; simp [m,C,lift,hr]
  · simp

#print axioms extract
#print axioms promise
#print axioms realize
end
end Bag.Effective.Sel
