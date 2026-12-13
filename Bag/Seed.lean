import Bag.Shannon
import Bag.Morphism
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin

namespace Bag.Sample
open Finset
noncomputable section

/-- The finite entropy profiles of `s` extend to an algebra with extraction. -/
def Extends (s : Sample) : Prop := ∀ (x : ℕ → s.Var) (N : ℕ),
  ∃ I : Info (Finset ℕ), @Extract (Finset ℕ) _ _ I ∧
    ∀ t : Finset ℕ, (∀ j ∈ t, j < N) → @Info.H _ _ _ I t = H (t.sup x)

/-- It is enough to number partitions, independently of their original codomains. -/
theorem var_finite (s : Sample) : Finite s.Var := by
  classical
  apply Finite.of_injective (fun a : s.Var => a.same)
  intro a b eq
  change a.same = b.same at eq
  exact le_antisymm (Var.le (fun h => by rw [eq]; exact h))
    (Var.le (fun h => by rw [← eq]; exact h))

theorem numbering (s : Sample) : ∃ (x : ℕ → s.Var) (N : ℕ) (u : s.Var → ℕ),
    (∀ a, u a < N) ∧ ∀ a, x (u a) = a := by
  let _ : Finite s.Var := var_finite s
  let _ : Fintype s.Var := Fintype.ofFinite _
  let n := Fintype.card s.Var
  let e := Fintype.equivFin s.Var
  let x (i : ℕ) := if hi : i < n then e.symm ⟨i,hi⟩ else ⊥
  refine ⟨x,n,fun a => (e a).val,fun a => (e a).isLt,fun a => ?_⟩
  have small : (e a).val < n := (e a).isLt
  simp only [x,dif_pos small,Fin.eta,e.symm_apply_apply]

theorem sup_singletons {α : Type*} (u : α → ℕ) (t : Finset α) :
    (t.sup fun a => ({u a} : Finset ℕ)) = t.image u := by
  ext j
  simp only [Finset.mem_sup,mem_singleton,mem_image,eq_comm]

variable {s : Sample}

/-- Use singleton labels only on the generators. A join of labels need not be
    the label of the joined partition. Their entropies agree by construction. -/
theorem Extends.embeds (ok : s.Extends) :
    ∃ I : Info (Finset ℕ), @Extract (Finset ℕ) _ _ I ∧
      ∃ f : s.Var → Finset ℕ, @Profile s.Var (Finset ℕ) _ _ _ _ _ I f 1 := by
  obtain ⟨x,n,u,small,inv⟩ := numbering s
  obtain ⟨I,hI,p⟩ := ok x n
  letI : Info (Finset ℕ) := I
  refine ⟨I,hI,fun a => {u a},fun t => ?_⟩
  have b : ∀ j ∈ t.image u, j < n := by
    intro j hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hj
    exact small a
  rw [sup_singletons,p _ b,Finset.sup_image,one_mul]
  simp only [Function.comp_def,inv]
  rfl

/-- Soundness on an arbitrary finite, possibly nonuniform, probability space,
    conditional solely on extension of its finite entropy profiles. -/
theorem Extends.sound (ok : s.Extends) {σ : Type*} [Fintype σ] (prog : σ → Ins σ)
    (i : σ) (h : ¬ Stops prog i) (v : Values (St σ) s.Var) : Law prog i v := by
  obtain ⟨I,hI,f,profile⟩ := ok.embeds
  letI : Info (Finset ℕ) := I
  letI : Extract (Finset ℕ) := hI
  exact (profile.law_iff zero_lt_one prog i v _).mp (Bag.sound prog i h (v.map f))

#print axioms Extends.embeds
#print axioms Extends.sound
end
end Bag.Sample
