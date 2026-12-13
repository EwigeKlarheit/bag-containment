import Bag.Raw
import Bag.EffectiveSearch

namespace Bag.Effective.FiniteSearch
open Finset
open scoped Classical
noncomputable section
variable {V D K : Type} [DecidableEq K] {n : ℕ}

def represent (f : V → K) (l : List V) (g : V → ℕ) : Table K :=
  l.map (fun v => (f v,g v))

omit [DecidableEq K] in
theorem in_enums (f : V → K) (l : List V) (g : V → ℕ) (hg : ∀ v, g v < n) :
    represent f l g ∈ enums (l.map f) n := by
  induction l with
  | nil => simp [represent,enums]
  | cons v l ih =>
    rw [enums,List.map_cons,List.foldr_cons,List.mem_flatMap]
    exact ⟨g v,List.mem_range.mpr (hg v),List.mem_map.mpr ⟨_,ih,rfl⟩⟩

theorem from_enums {l : List K} {x : Table K} (nodup : l.Nodup) (h : x ∈ enums l n) :
    (∀ k ∈ l, look x k < n) ∧ l.map (fun k => (k,look x k)) = x := by
  induction l generalizing x with
  | nil => simp [enums] at h; simp [h]
  | cons v l ih =>
    rw [enums,List.foldr_cons,List.mem_flatMap] at h
    obtain ⟨j,hj,m⟩ := h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
    obtain ⟨nv,nd⟩ := List.nodup_cons.mp nodup
    obtain ⟨g,e⟩ := ih nd hy
    have ne (k : K) (hk : k ∈ l) : v ≠ k := fun h => nv (h ▸ hk)
    constructor
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|r
      · simpa [look] using List.mem_range.mp hj
      · simpa [look,ne k r] using g k r
    · rw [List.map_cons]
      congr 1
      · simp [look]
      · refine Eq.trans ?_ e
        apply List.map_congr_left
        intro k hk
        simp [look,ne k hk]

variable [Fintype V] [Fintype D]

theorem enum_sum {f : V → K} (inj : Function.Injective f)
    {l : List V} (nd : l.Nodup) (all : ∀ v, v ∈ l)
    (e : D ≃ Fin n) (g : Table K → ℕ) (h : (V → D) → ℕ)
    (link : ∀ x, h x = g (represent f l (fun v => (e (x v)).val))) :
    ((enums (l.map f) n).map g).sum = ∑ x, h x := by
  classical
  rw [← List.sum_toFinset g (enums_nodup _ _)]
  symm
  let u (x : V → D) (v : V) := (e (x v)).val
  refine sum_bij (fun x _ => represent f l (u x))
    (fun x _ => List.mem_toFinset.mpr (in_enums f l _ (fun v => (e (x v)).isLt))) ?_ ?_
    (fun x _ => link x)
  · intro x _ y _ eq
    funext v
    apply e.injective
    apply Fin.ext
    exact (lookup inj (u x) l (all v)).symm.trans
      ((congrArg (fun r => look r (f v)) eq).trans (lookup inj (u y) l (all v)))
  · intro y hy
    obtain ⟨bound,eq⟩ := from_enums (nd.map inj) (List.mem_toFinset.mp hy)
    let x (v : V) : D :=
      e.symm ⟨look y (f v),bound _ (List.mem_map_of_mem (all v))⟩
    refine ⟨x,mem_univ _,?_⟩
    rw [List.map_map] at eq
    simpa only [represent,u,x,Equiv.apply_symm_apply,Function.comp_def] using eq

#print axioms enum_sum
end
end Bag.Effective.FiniteSearch
