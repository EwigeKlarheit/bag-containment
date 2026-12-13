import Bag.EffectivePorts

/- Exact realization of arbitrary finite multiplicities by a set of
   binary edges. In particular, hidden vertex choices contribute one
   extension per registered copy, not a number of local walks. -/
namespace Bag.Raw.Corridor
open scoped Classical
noncomputable section
variable {R D : Type} {a : R → Type}
variable (m : Layout a) (d : Input a D)

def Record (r : R) (z : a r → Domain m d) (v : Domain m d) : Prop :=
  ∃ (x : a r → D) (k : Fin (d r x)),
    z = Sum.inl ∘ x ∧ v = .inr (.inl ⟨r,x,k⟩)

theorem all_ports (r : R) (z : a r → Domain m d) (v : Domain m d) :
    (∀ i ∈ m.ports r, Registered m d r i (z i) v) ↔ Record m d r z v := by
  constructor
  · intro h
    obtain ⟨i⟩ := m.positive r
    obtain ⟨x,k,_,e⟩ := h i (m.all r i)
    refine ⟨x,k,?_,e⟩
    funext j
    obtain ⟨y,l,g,q⟩ := h j (m.all r j)
    have same : (⟨r,x,k⟩ : Fact d) = ⟨r,y,l⟩ := Sum.inl.inj (Sum.inr.inj (e.symm.trans q))
    cases same
    exact g
  · rintro ⟨x,k,rfl,rfl⟩ i _
    exact ⟨x,k,rfl,rfl⟩

variable [Fintype D] [Fintype R] [∀ r, Fintype (a r)]

theorem eval_ray (r : R) (i : a r) (z : a r → Domain m d) (v : Domain m d) :
    (rays m r i).eval (netDB (model m d)) (Sum.elim z (fun _ => v)) =
      if Registered m d r i (z i) v then 1 else 0 := by
  rw [rays,Gadget.eval_wire]
  have fn : Sum.elim z (fun _ : Unit => v) ∘ ends (.inl i) (.inr ()) = ends (z i) v := by
    funext b
    cases b <;> rfl
  rw [fn,value_arm _ _ _ (unique_port m d r i (z i) v)]
  simp only [port_iff]

theorem interpret (r : R) (z : a r → Domain m d) :
    Gadget.read (branch m) (netDB (model m d)) r z =
      ∑ v, if Record m d r z v then 1 else 0 := by
  simp only [Gadget.read,branch,eval_center,Open.eval_each]
  apply Finset.sum_congr rfl
  intro v _
  simp only [eval_ray]
  rw [bool_prod]
  simp only [all_ports]

omit [Fintype D] [Fintype R] [∀ r, Fintype (a r)] in
theorem record_inj (r : R) (x : a r → D) :
    Function.Injective (fun k : Fin (d r x) =>
      Sum.inr (Sum.inl ⟨r,x,k⟩) : Fin (d r x) → Domain m d) := by
  intro i j e
  have eq : (⟨r,x,i⟩ : Fact d) = ⟨r,x,j⟩ := Sum.inl.inj (Sum.inr.inj e)
  cases eq
  rfl

theorem model_eq : Gadget.Realizes Sum.inl d
    (Gadget.read (branch m) (netDB (model m d))) := by
  constructor
  · exact Sum.inl_injective
  · intro r x
    rw [interpret]
    let f : Fin (d r x) → Domain m d := fun k => .inr (.inl ⟨r,x,k⟩)
    have size : (∑ _k : Fin (d r x), (1 : ℕ)) = d r x := by simp
    refine Eq.trans ?_ size
    symm
    refine Fintype.sum_of_injective f (record_inj m d r x) _ _ ?_ ?_
    · intro v hv
      apply if_neg
      rintro ⟨y,k,e,rfl⟩
      have xy : x = y := funext fun i => Sum.inl.inj (congrFun e i)
      subst y
      exact hv ⟨k,rfl⟩
    · intro k
      exact (if_pos ⟨x,k,rfl,rfl⟩).symm
  · intro r z nz i
    by_contra h
    apply nz
    rw [interpret]
    apply Finset.sum_eq_zero
    intro v _
    apply if_neg
    rintro ⟨x,k,rfl,_⟩
    exact h ⟨x i,rfl⟩

theorem faithful : Gadget.Faithful (branch m) := by
  intro X _ t
  exact ⟨Domain m t,inferInstance,netDB (model m t),Sum.inl,net_set _,model_eq m t⟩

theorem binary_transfer (q p : CQ a) (hq : q.Safe) (hp : p.Safe) :
    ((Gadget.expand (branch m) q).Bag (Gadget.expand (branch m) p) ↔ q.Bag p) ∧
    ((Gadget.expand (branch m) q).SetInput (Gadget.expand (branch m) p) ↔ q.Bag p) :=
  Gadget.transfer _ (faithful m) q p hq hp

#print axioms interpret
#print axioms model_eq
#print axioms faithful
#print axioms binary_transfer
end
end Bag.Raw.Corridor
