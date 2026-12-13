import Bag.EffectiveSpike

namespace Bag.Raw.Gadget
variable {R D E F : Type} {a : R → Type}
theorem Realizes.comp {d : Input a D} {e : Input a E} {f : Input a F}
    {u : D → E} {v : E → F} (h : Realizes u d e) (k : Realizes v e f) :
    Realizes (v ∘ u) d f := by
  refine ⟨k.inj.comp h.inj,fun r x => (k.on_image r (u ∘ x)).trans (h.on_image r x),?_⟩
  intro r x nz i
  choose y hy using k.range r x nz
  have eq : v ∘ y = x := funext hy
  rw [← eq,k.on_image] at nz
  obtain ⟨z,hz⟩ := h.range _ _ nz i
  exact ⟨z,(congrArg v hz).trans (hy i)⟩
end Bag.Raw.Gadget

namespace Bag.Raw.Corridor
open scoped Classical
noncomputable section
variable {R D : Type} {a : R → Type}
variable (m : Layout a) (d : Input a D) (w : D → ℕ)
variable [Fintype D] [Fintype R] [∀ r, Fintype (a r)]

theorem spike_ray (r : R) (x : a r → Domain m d) (v : Domain m d) (i : a r) :
    (rays m r i).eval ((model m d).spike w) (Sum.elim (some ∘ x) (fun _ => some v)) =
    (rays m r i).eval (netDB (model m d)) (Sum.elim x (fun _ => v)) := by
  rw [rays,Gadget.eval_wire,Gadget.eval_wire]
  rw [show Sum.elim (some ∘ x) (fun _ : Unit => some v) = some ∘ Sum.elim x (fun _ => v) by
    funext j; cases j <;> rfl]
  exact (model m d).spike_arm w _ _

theorem exposed (r : R) (z : a r → Option (Domain m d)) (v : Option (Domain m d))
    (h : (Open.each (rays m r) (m.ports r)).eval ((model m d).spike w)
      (Sum.elim z (fun _ => v)) ≠ 0) (i : a r) :
    z i ∈ Set.range some ∧ v ∈ Set.range some := by
  rw [Open.eval_each] at h
  have nz : (rays m r i).eval ((model m d).spike w) (Sum.elim z (fun _ => v)) ≠ 0 :=
    fun e => h (List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨i,m.all r i,e⟩))
  rw [rays,Gadget.eval_wire] at nz
  have e := (model m d).spike_ends w _ _ nz
  exact ⟨e false,e true⟩

theorem spike_model : Gadget.Realizes (some ∘ Sum.inl) d
    (Gadget.read (branch m) ((model m d).spike w)) := by
  refine (model_eq m d).comp (v:=some) ⟨Option.some_injective _,?_,?_⟩
  · intro r x
    simp only [Gadget.read,branch,eval_center]
    symm
    refine Fintype.sum_of_injective some (Option.some_injective _) _ _ ?_ ?_
    · intro v hv
      obtain ⟨i⟩ := m.positive r
      by_contra nz
      exact hv (exposed m d w r _ _ nz i).2
    · intro v
      simp only [Open.eval_each]
      congr 1
      exact List.map_congr_left (fun i _ => (spike_ray m d w r x v i).symm)
  · intro r x nz i
    simp only [Gadget.read,branch,eval_center] at nz
    by_contra h
    exact nz (Finset.sum_eq_zero (fun v _ => by
      by_contra ne
      exact h (exposed m d w r _ _ ne i).1))

#print axioms spike_model
end
end Bag.Raw.Corridor
