import Bag.EffectiveHooks

namespace Bag.Effective.Sel
open Raw Corridor Finset
open scoped Classical
noncomputable section
variable {R D : Type} {a : R → Type}

variable (m : Layout (Hub.ar (ar a))) (q p : CQ a)

theorem raw_witness [Fintype D] (d : Input binary D)
    (bad : (wired m (P' q p)).eval d < (wired m (Q q p)).eval d) :
    ∃ (s : Input a D) (t j : D), p.eval s < q.eval s ∧ q.eval s < edge d t j := by
  rw [evaluate,evaluate] at bad
  obtain ⟨j,_,hj⟩ := exists_lt_of_sum_lt bad
  obtain ⟨c,_,hc⟩ := exists_lt_of_sum_lt hj
  obtain ⟨s,t,h1,h2⟩ := extract q p (sliceDB m d c j) (Nat.lt_of_mul_lt_mul_left hc)
  exact ⟨s,t,j,h1,h2⟩

theorem wired_set : (wired m (Q q p)).SetInput (wired m (P' q p)) := by
  intro D _ d hd
  by_contra! h
  obtain ⟨s,t,j,h1,h2⟩ := raw_witness m q p d h
  have le : edge d t j ≤ 1 := hd () _
  omega

theorem wired_sound (h : q.Bag p) :
    (wired m (Q q p)).Bag (wired m (P' q p)) := by
  intro D _ d
  by_contra! e
  obtain ⟨s,_,_,lt,_⟩ := raw_witness m q p d e
  exact lt.not_ge (h D _)

theorem take_slice {X Y : Type} {s : Input (ar a) X} {u : X}
    {d' : Input (Hub.ar (ar a)) Y} {f : X → Y}
    (r : Gadget.Realizes f (Hub.single s u) d') :
    Gadget.Realizes f s (Hub.slice d' (f u)) := by
  refine ⟨r.inj,?_,?_⟩
  · intro i x
    let y := Sum.elim (fun _ : Unit => u) x
    have eq : Sum.elim (fun _ : Unit => f u) (f ∘ x) = f ∘ y := by
      funext j; cases j <;> rfl
    rw [Hub.slice,eq,r.on_image]
    simp [Hub.single,y]
  · intro i x nz j
    exact r.range i (Sum.elim (fun _ => f u) x) nz (.inr j)

variable {X : Type} [Fintype D] [Fintype X] (d : Input a D) (t b : D)

structure Oracle (e : D → X) (g : Input binary X) where
  real : Gadget.Realizes e (Hub.single (feed (lift q d t b)) t)
    (Gadget.read (branch m) g)
  apex : X
  weight : ∀ x, edge g (e x) apex = (lift q d t b).E x
  inside : ∀ x, edge g x apex ≠ 0 → x ∈ Set.range e
  unique : ∀ x y j, edge g (e x) j ≠ 0 → edge g (e y) j ≠ 0 → j ≠ apex → x = y

variable {m q d t b} {e : D → X} {g : Input binary X}
theorem Oracle.true_slice (r : Oracle m q d t b e g) :
    Gadget.Realizes e (feed (lift q d t b)) (sliceDB m g (e t) r.apex) := by
  have h := take_slice r.real
  refine ⟨h.inj,?_,?_⟩
  · rintro ((_|_)|i) x
    · exact h.on_image (.inl false) x
    · exact r.weight (x ())
    · exact h.on_image (.inr i) x
  · rintro ((_|_)|i) x nz j
    · exact h.range (.inl false) x nz j
    · change Unit at j
      cases j
      exact r.inside (x ()) nz
    · exact h.range (.inr i) x nz j

#print axioms raw_witness
#print axioms wired_set
#print axioms wired_sound
#print axioms Oracle.true_slice
end
end Bag.Effective.Sel
