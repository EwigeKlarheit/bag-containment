import Bag.EffectiveLists
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin

namespace Bag.Effective
noncomputable section

abbrev Col (d : Index) := Fin (d.1+1) × Fin (d.2+1)

def read (d x : Index) : Col d :=
  (⟨min x.1 d.1, Nat.lt_succ_of_le (min_le_right _ _)⟩,
   ⟨min x.2 d.2, Nat.lt_succ_of_le (min_le_right _ _)⟩)

def support (d : Index) (s : Support) : Finset (Col d) := (s.map (read d)).toFinset

def keep (s : Support) : Terms := List.casesOn s [] (fun _ _ => [s])
def trim (w : Sides) : Sides := (w.1.flatMap keep, w.2.flatMap keep)

theorem pr_keep : Primrec keep :=
  Primrec.list_casesOn (h:=fun (s : Support) (_ : Index × Support) => [s]) Primrec.id
    (Primrec.const []) (.mk (Primrec.list_cons.comp Primrec.fst (Primrec.const [])))

theorem pr_trim : Primrec trim :=
  (Primrec.list_flatMap Primrec.fst (pr_keep.comp Primrec.snd).to₂).pair
    (Primrec.list_flatMap Primrec.snd (pr_keep.comp Primrec.snd).to₂)

theorem keep_map (d : Index) (l : Terms) :
    ((l.flatMap keep).map (support d)) =
      (l.map (support d)).filter (fun s => decide (s ≠ ∅)) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    cases s with
    | nil => simp [keep,support] at ih ⊢; exact ih
    | cons a s =>
      have pos : support d (a :: s) ≠ ∅ := by
        intro h
        have hm : read d a ∈ support d (a :: s) := by simp [support]
        rw [h] at hm
        exact Finset.notMem_empty _ hm
      simp only [List.flatMap_cons,List.map_append,List.map_cons,List.filter_cons,
        decide_eq_true_eq,if_pos pos,ih]
      rfl

theorem support_map {α : Type} (s : Finset α) (f : α → Index) (d : Index) :
    support d (s.toList.map f) = s.image (read d ∘ f) := by
  ext a
  simp [support]

#print axioms pr_trim
#print axioms keep_map
end
end Bag.Effective

