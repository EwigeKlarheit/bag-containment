import Bag.Star
import Bag.EntropyCounter
import Bag.EntropyLaw
import Mathlib.Tactic.DeriveFintype

namespace Bag
open Finset
noncomputable section
open scoped Classical
namespace Form
variable {I W : Type} {s : Sample}

def nil : Form I := ⟨[],[]⟩
def plus (p q : Form I) : Form I := ⟨p.pos ++ q.pos,p.neg ++ q.neg⟩
infixr:64 " ⊞ₑ " => plus
def negation (p : Form I) : Form I := ⟨p.neg,p.pos⟩
def piece (t : Finset I) : Form I := ⟨[t],[]⟩
def check (p : Prop) [Decidable p] (t : Form I) := if p then t else nil
def collect (f : W → Form I) (L : List W) : Form I :=
  L.foldr (fun w r => f w ⊞ₑ r) nil
def addAll [Fintype W] (f : W → Form I) := collect f univ.toList
def times (n : ℕ) (p : Form I) := collect id (List.replicate n p)
def score (x : I → s.Var) (p : Form I) := evalList x p.pos - evalList x p.neg

variable (x : I → s.Var)

theorem score_nil : score x nil = 0 := by simp [score,nil,evalList]
theorem score_piece (A : Finset I) : score x (piece A) = H (A.sup x) := by
  simp [score,piece,evalList]
theorem score_add (p q : Form I) : score x (p ⊞ₑ q) = score x p + score x q := by
  simp only [score,plus,evalList,List.map_append,List.sum_append]
  ring
theorem score_neg (p : Form I) : score x (negation p) = -score x p := by
  simp only [score,negation,neg_sub]
theorem score_check (p : Prop) [Decidable p] (t : Form I) :
    score x (check p t) = if p then score x t else 0 := by
  unfold check
  split <;> [rfl; exact score_nil _]
theorem score_collect (f : W → Form I) (L : List W) :
    score x (collect f L) = (L.map fun w => score x (f w)).sum := by
  induction L with
  | nil => exact score_nil _
  | cons i L ih =>
    change score x (f i ⊞ₑ collect f L) = _
    rw [score_add,ih]; rfl
theorem score_sum [Fintype W] (f : W → Form I) :
    score x (addAll f) = ∑ i, score x (f i) := by
  rw [addAll,score_collect,← List.sum_toFinset _ (Finset.nodup_toList _),toList_toFinset]
theorem score_times (n : ℕ) (p : Form I) : score x (times n p) = (n:ℝ)*score x p := by
  rw [times,score_collect,List.map_replicate,List.sum_replicate,nsmul_eq_mul]; rfl

theorem score_ite (p : Prop) [Decidable p] (a b : Form I) :
    score x (if p then a else b) = if p then score x a else score x b := by split <;> rfl

theorem good_iff (F : Form I) : F.Good x ↔ 0 ≤ score x F := sub_nonneg.symm

/-- Positive arity can be ensured even for a general entropy formula. -/
def trim (F : Form I) : Form I :=
  ⟨F.pos.filter (fun t => t ≠ ∅),F.neg.filter (fun t => t ≠ ∅)⟩

theorem zero_omit (L : List (Finset I)) :
    evalList x (L.filter (fun t => t ≠ ∅)) = evalList x L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases ha : a = ∅
    · subst a; simpa [evalList,Info.zero] using ih
    · simp only [List.filter_cons,decide_eq_true_eq,if_pos ha]
      unfold evalList at *
      simp only [List.map_cons,List.sum_cons,ih]
theorem trim_iff (F : Form I) : F.trim.Good x ↔ F.Good x := by
  unfold Good trim; rw [zero_omit,zero_omit]
end Form

/-- A finite alphabet with a separate letter for each slot of the input table.
    Unused slots are harmless extra columns of the full relation. -/
inductive Letter (σ : Type) where
  | x (i : Ix)
  | unit (i j : Ix)
  | T (i j : Ix)
  | T₂ (i j : Ix)
  | T₃ (i j : Ix)
  | G (a : Action) (z : Bool) (i j : Ix)
  | Z (i : Ix)
  | D₂ (r : Fin 2) (i : Ix)
  | D₃ (r : Fin 3) (i : Ix)
  | X (s : σ) (i : Ix)
  | Y (s : σ) (j : Bool) (i : Ix)
  | R (s : σ) (j z : Bool) (i : Ix)
  deriving Fintype

variable {σ α β : Type}
def letters (σ : Type) : Values σ (Letter σ) where
  x := Letter.x
  unit := Letter.unit
  T := Letter.T
  T₂ := Letter.T₂
  T₃ := Letter.T₃
  G := Letter.G
  Z := Letter.Z
  D₂ := Letter.D₂
  D₃ := Letter.D₃
  X := Letter.X
  Y := Letter.Y
  R := Letter.R

def Values.read (v : Values σ α) : Letter σ → α
  | .x i => v.x i
  | .unit i j => v.unit i j
  | .T i j => v.T i j
  | .T₂ i j => v.T₂ i j
  | .T₃ i j => v.T₃ i j
  | .G a z i j => v.G a z i j
  | .Z i => v.Z i
  | .D₂ r i => v.D₂ r i
  | .D₃ r i => v.D₃ r i
  | .X s i => v.X s i
  | .Y s j i => v.Y s j i
  | .R s j z i => v.R s j z i

theorem unpack (v : Values σ α) (f : α → β) :
    (letters σ).map (f ∘ v.read) = v.map f := rfl

end
end Bag
