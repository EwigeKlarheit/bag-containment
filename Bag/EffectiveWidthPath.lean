import Bag.EffectiveWidthEach

/- A path is indexed by natural time, with an equivalent finite witness
   for every finite query. Expansion refines each old time into one slot
   per occurrence. Only one gadget contributes private vertices at a time. -/
namespace Bag.Raw.Width
open scoped Classical
open Finset
noncomputable section
variable {V R S : Type} {a : R → Type} {b : S → Type}

def Path (l : Body a V) (k : ℕ) : Prop :=
  ∃ B : ℕ → Finset V, (∀ i, (B i).card ≤ k+1) ∧ (∀ v, ∃ i, v ∈ B i) ∧
    (∀ i j t, i ≤ j → j ≤ t → ∀ v, v ∈ B i → v ∈ B t → v ∈ B j) ∧
    ∀ u ∈ l, ∃ n, ∀ i, u.args i ∈ B n

theorem finite_path [Fintype V] (l : Body a V) (k : ℕ) (h : Path l k) :
    ∃ (N : ℕ) (B : Fin (N+1) → Finset V),
      (∀ i, (B i).card ≤ k+1) ∧ (∀ v, ∃ i, v ∈ B i) ∧
      (∀ i j t, i ≤ j → j ≤ t → ∀ v, v ∈ B i → v ∈ B t → v ∈ B j) ∧
      ∀ u ∈ l, ∃ n, ∀ i, u.args i ∈ B n := by
  obtain ⟨B,w,all,span,cover⟩ := h
  choose e he using all
  choose r hr using fun i => cover (l.get i) (l.get_mem i)
  refine ⟨univ.sup e + univ.sup r,fun i => B i.val,fun i => w _,?_,
    fun i j t => span i.val j.val t.val,?_⟩
  · intro v
    exact ⟨⟨e v,Nat.lt_succ_of_le ((le_sup (mem_univ v)).trans
      (Nat.le_add_right _ _))⟩,he v⟩
  · intro u hu
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hu
    exact ⟨⟨r i,Nat.lt_succ_of_le ((le_sup (mem_univ i)).trans
      (Nat.le_add_left _ _))⟩,hr i⟩

theorem path_expand (G : Gadget.Family a b) (q : CQ a) (k c : ℕ)
    (h : Path q.body k) (hc : ∀ r, Fintype.card (G r).Y ≤ c) :
    Path (Gadget.expand G q).body (k+c) := by
  obtain ⟨B,w,all,span,cover⟩ := h
  choose atB he using fun i => cover (q.body.get i) (q.body.get_mem i)
  let l := q.body
  let f := fun t : Atom a q.V => Gadget.wire (G t.sym) t.args
  let N := l.length + 1
  have pos : 0 < N := Nat.succ_pos _
  let tick := fun i : Fin l.length => N * atB i + i.val
  have dv (i : Fin l.length) : tick i / N = atB i := by
    rw [show tick i = N * atB i + i.val from rfl,Nat.mul_add_div pos,
      Nat.div_eq_of_lt (show i.val < N from Nat.lt_succ_of_lt i.isLt),Nat.add_zero]
  have inj : Function.Injective tick := by
    intro i j hij
    apply Fin.ext
    have hmod := congrArg (· % N) hij
    simp only [tick,Nat.mul_add_mod,Nat.mod_eq_of_lt (show i.val < N from Nat.lt_succ_of_lt i.isLt),
      Nat.mod_eq_of_lt (show j.val < N from Nat.lt_succ_of_lt j.isLt)] at hmod
    exact hmod
  let P : ℕ → Finset (Open.each f l).Y := fun t =>
    univ.filter (fun v => ∃ i u, point f l i u = v ∧ t = tick i)
  have mem (t) (v) : v ∈ P t ↔ ∃ i u, point f l i u = v ∧ t = tick i := by
    simp [P]
  have sz (t) : (P t).card ≤ c := by
    rcases (P t).eq_empty_or_nonempty with emp|⟨v,hv⟩
    · simp [emp]
    obtain ⟨i,u,rfl,rfl⟩ := (mem t v).mp hv
    have sub : P (tick i) ⊆ univ.image (point f l i) := by
      intro z hz
      obtain ⟨j,p,eq,et⟩ := (mem _ _).mp hz
      obtain rfl := inj et
      exact mem_image.mpr ⟨_,mem_univ _,eq⟩
    exact (card_le_card sub).trans (card_image_le.trans
      ((card_univ.trans_le (hc (l.get i).sym))))
  let D := fun t => (B (t / N)).disjSum (P t)
  change Path (Open.each f l).body (k+c)
  refine ⟨D,?_,?_,?_,?_⟩
  · intro t
    rw [show D t = _ from rfl,card_disjSum]
    have := w (t/N)
    have := sz t
    omega
  · rintro (v|v)
    · obtain ⟨i,hi⟩ := all v
      refine ⟨N*i,inl_mem_disjSum.mpr ?_⟩
      simpa [Nat.mul_div_cancel_left _ pos] using hi
    · obtain ⟨i,u,rfl⟩ := point_all f l v
      exact ⟨tick i,inr_mem_disjSum.mpr ((mem _ _).mpr ⟨i,u,rfl,rfl⟩)⟩
  · rintro x y z hxy hyz (v|v) hx hz
    · exact inl_mem_disjSum.mpr (span _ _ _ (Nat.div_le_div_right hxy)
        (Nat.div_le_div_right hyz) _ (inl_mem_disjSum.mp hx) (inl_mem_disjSum.mp hz))
    · obtain ⟨i,u,rfl,ex⟩ := (mem _ _).mp (inr_mem_disjSum.mp hx)
      obtain ⟨j,p,eq,ez⟩ := (mem _ _).mp (inr_mem_disjSum.mp hz)
      have ji := point_separate f l p u eq
      have ey : y = x := by rw [ji] at ez; omega
      rw [ey]; exact hx
  · intro u hu
    obtain ⟨i,v,hv,rfl⟩ := (mem_each f l u).mp hu
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hv
    refine ⟨tick i,?_⟩
    intro j
    change put f l i (Sum.map (l.get i).args id (e.args j)) ∈ D (tick i)
    cases e.args j with
    | inl p =>
      apply inl_mem_disjSum.mpr
      rw [dv]
      exact he i p
    | inr p => exact inr_mem_disjSum.mpr ((mem _ _).mpr ⟨i,p,rfl,rfl⟩)

theorem path_fixed [Fintype R] (G : Gadget.Family a b) :
    ∃ c, ∀ (q : CQ a) (k : ℕ), Path q.body k → Path (Gadget.expand G q).body (k+c) :=
  ⟨univ.sup (fun r => Fintype.card (G r).Y),
    fun q k h => path_expand G q k _ h (fun r => le_sup (f:=fun r => Fintype.card (G r).Y) (mem_univ r))⟩

#print axioms finite_path
#print axioms path_expand
#print axioms path_fixed
end
end Bag.Raw.Width
