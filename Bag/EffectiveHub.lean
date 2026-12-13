import Bag.EffectiveSubstitute

/- A common new variable is used once by each atom; slicing on its
   value gives back an ordinary database, with no increase of domain. -/
namespace Bag.Raw.Hub
open scoped Classical
noncomputable section
variable {R V D : Type} {a : R → Type}

abbrev ar (a : R → Type) (r : R) := Unit ⊕ a r

def tag (u : Atom a V) : Atom (ar a) (Unit ⊕ V) :=
  ⟨u.sym,Sum.map id u.args⟩

def openAt (q : CQ a) : Open (ar a) Unit where
  Y := q.V
  body := q.body.map tag

def star (q : CQ a) := (openAt q).close

def slice (d : Input (ar a) D) (c : D) : Input a D :=
  fun r x => d r (Sum.elim (fun _ => c) x)

theorem eval_star [Fintype D] (q : CQ a) (d : Input (ar a) D) :
    (star q).eval d = ∑ c : D, q.eval (slice d c) := by
  rw [star, Open.eval_close]
  letI : DecidableEq Unit := fun x y => Classical.propDecidable (x = y)
  refine Fintype.sum_equiv (Equiv.funUnique Unit D) ((openAt q).eval d) (fun c => q.eval (slice d c)) (fun x => ?_)
  unfold Open.eval CQ.eval
  refine Finset.sum_congr rfl (fun y _ => ?_)
  unfold Body.wt
  simp only [openAt,List.map_map]
  congr 1
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_apply,tag,Sum.elim_comp_map,slice]
  rfl

theorem lower [Fintype D] (q p : CQ a) (d : Input (ar a) D)
    (h : (star p).eval d < (star q).eval d) :
    ∃ c : D, p.eval (slice d c) < q.eval (slice d c) := by
  rw [eval_star,eval_star] at h
  by_contra! no
  exact h.not_ge (Finset.sum_le_sum (fun i _ => no i))

theorem safe (q : CQ a) (h : q.Safe) (he : q.body ≠ []) : (star q).Safe := by
  rintro (⟨⟩|v)
  · obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ he
    exact ⟨tag y,List.mem_map_of_mem hy,.inl (),rfl⟩
  · obtain ⟨u,hu,i,rfl⟩ := h v
    exact ⟨tag u,List.mem_map_of_mem hu,.inr i,rfl⟩

def single (d : Input a D) (c : D) : Input (ar a) D :=
  fun r x => if x (.inl ()) = c then d r (x ∘ Sum.inr) else 0

theorem exact_star [Fintype D] (q : CQ a) (he : q.body ≠ []) (d : Input a D) (c : D) :
    (star q).eval (single d c) = q.eval d := by
  rw [eval_star, Finset.sum_eq_single c]
  · have e : slice (single d c) c = d := by
      funext r x
      simp [slice,single]
    rw [e]
  · intro v _ hv
    apply Finset.sum_eq_zero
    intro y _
    obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ he
    exact List.prod_eq_zero_iff.mpr
      (List.mem_map.mpr ⟨u,hu,by simp [slice,single,hv]⟩)
  · simp

theorem transfer (q p : CQ a) (hq : q.body ≠ []) (hp : p.body ≠ [])
    (ha : q.Positive) : (star q).Bag (star p) ↔ q.Bag p := by
  constructor
  · intro h D _ d
    by_cases e : Nonempty D
    · obtain ⟨c⟩ := e
      specialize h D (single d c)
      rwa [exact_star q hq,exact_star p hp] at h
    · obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ hq
      obtain ⟨i⟩ := ha u hu
      have z : q.eval d = 0 := Finset.sum_eq_zero
        (fun x _ => (e ⟨x (u.args i)⟩).elim)
      exact z.le.trans (Nat.zero_le _)
  · intro h D _ d
    rw [eval_star,eval_star]
    exact Finset.sum_le_sum (fun i _ => h D _)

#print axioms eval_star
#print axioms lower
#print axioms safe
#print axioms transfer
end
end Bag.Raw.Hub
