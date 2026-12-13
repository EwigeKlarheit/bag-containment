import Bag.EffectiveHookSound

namespace Bag.Effective.Sel
open Raw Corridor Finset
open scoped Classical
noncomputable section
variable {R D X : Type} {a : R → Type}
variable [Fintype D] [Fintype X] {m : Layout (Hub.ar (ar a))}
    {q : CQ a} {d : Input a D} {t b : D} {e : D → X} {g : Input binary X}

theorem Oracle.no_leak (r : Oracle m q d t b e g) (ne : t ≠ b)
    (j c x y : X) (a1 : edge g c j ≠ 0)
    (a2 : (decode (sliceDB m g c j)).L x y ≠ 0)
    (a3 : (decode (sliceDB m g c j)).E y ≠ 0) :
    c = e t ∧ j = r.apex := by
  let z : Hub.ar (ar a) (.inl false) → X :=
    Sum.elim (fun _ => c) (Marked.two x y)
  have nz : Gadget.read (branch m) g (.inl false) z ≠ 0 := a2
  choose u hu using r.real.range (.inl false) z nz
  rw [← show e ∘ u = z from funext hu,r.real.on_image] at nz
  have h : u (.inl ()) = t ∧ u (.inr true) = b := by
    simp only [Hub.single,feed,lift,Function.comp_apply] at nz
    split_ifs at nz <;> first | contradiction | tauto
  have hc : e t = c := h.1 ▸ (show e (u (.inl ())) = c from hu (.inl ()))
  have hy : e b = y := h.2 ▸ (show e (u (.inr true)) = y from hu (.inr true))
  exact ⟨hc.symm,by
    by_contra h'
    apply ne
    exact r.unique t b j (hc.symm ▸ a1) (hy.symm ▸ (show edge g y j ≠ 0 from a3)) h'⟩

theorem Oracle.focus (r : Oracle m q d t b e g) (p : CQ a) (ne : t ≠ b)
    (j c : X) (nz : edge g c j * (P' q p).eval (sliceDB m g c j) ≠ 0) :
    c = e t ∧ j = r.apex := by
  let u := sliceDB m g c j
  have nz' : (P' q p).eval (feed (decode u)) ≠ 0 := by
    rw [feed_decode]
    exact right_ne_zero_of_mul nz
  rw [eval_P] at nz'
  by_contra contra
  apply nz'; apply sum_eq_zero
  intro x _
  apply sum_eq_zero
  intro y _
  have zero : C q p (decode u) x y = 0 := by
    unfold C
    by_cases h : (decode u).L x y = 0
    · simp [h]
    by_cases h' : (decode u).E y = 0
    · simp [h']
    exact (contra (r.no_leak ne j c x y (left_ne_zero_of_mul nz) h h')).elim
  simp [zero]

theorem Oracle.gap (r : Oracle m q d t b e g) (p : CQ a) (ne : t ≠ b)
    (hq : q.Safe) (hp : p.Safe) (h : p.eval d < q.eval d) :
    (wired m (P' q p)).eval g < (wired m (Q q p)).eval g := by
  let L := fun z : CQ (ar a) => fun j c => edge g c j * z.eval (sliceDB m g c j)
  rw [evaluate,evaluate]
  change (∑ j, ∑ c, L (P' q p) j c) < (∑ j, ∑ c, L (Q q p) j c)
  rw [sum_eq_single r.apex, sum_eq_single (e t)]
  · apply lt_of_lt_of_le _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ r.apex))
    apply lt_of_lt_of_le _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ (e t)))
    have pos : 0 < edge g (e t) r.apex := by simp [r.weight,lift]
    apply Nat.mul_lt_mul_of_pos_left _ pos
    have u := realize _ _ d t b ne hq hp h
    obtain ⟨s,k,_⟩ := syntactic hq hp
    rwa [← Gadget.exact_count _ k r.true_slice,← Gadget.exact_count _ s r.true_slice]
  · intro c _ hc
    by_contra h'
    exact hc (r.focus p ne _ _ h').1
  · simp
  · intro j _ hj
    apply sum_eq_zero
    intro c _
    by_contra h'
    exact hj (r.focus p ne _ _ h').2
  · simp

#print axioms Oracle.gap
end
end Bag.Effective.Sel
