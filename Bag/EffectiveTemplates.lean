import Bag.EffectiveScore
import Bag.EffectiveSlot
import Bag.Reduction
import Mathlib.Data.Fintype.Sum

/- A fixed prefix transition and a fixed control block suffice for the
   effective reduction. Reordering terms is justified only at the level
   of their scores: no computability of arbitrary Finset.toList is assumed. -/
namespace Bag.Effective
open Reg Reg.Control Form Finset
noncomputable section

variable {σ τ : Type} {s : Sample}

def pieceAt (u : σ) (op : Ins σ) : Form (Letter σ) :=
  let v := letters σ
  Expand.localCost v.toLabels (v.X u) ⊞ₑ Expand.instruction v u op

theorem piece_score (x : Letter σ → s.Var) (u : σ) (op : Ins σ) :
    score x (pieceAt u op) =
      (((letters σ).map x).localCost (((letters σ).map x).X u)).val +
        (((letters σ).map x).instruction u op).val := by
  rw [pieceAt,score_add]
  exact congrArg₂ (·+·) (Expand.Agrees.loc x (letters σ).toLabels ((letters σ).X u))
    (Expand.Agrees.ins_ok x (letters σ) u op)

theorem piece_map (f : σ → τ) (u : σ) (op : Ins σ) (x : Letter τ → s.Var) :
    score (x ∘ relabel f) (pieceAt u op) = score x (pieceAt (f u) (op.map f)) := by
  rw [piece_score,piece_score]
  cases op <;> rfl

variable (b : Block)
variable {m n : ℕ}

def stateTerm (i : Control b n) (t : Fin 128) : Form (Glyph b n) :=
  pieceAt (i,t) (slow (code b n) (i,t))

def stat := Expand.penalty (letters _) (slow (code b 0))
def dyn := addAll (stateTerm b (n:=1) (.inl 1))
def sig := Expand.signal (letters (State b 0)) (beginAt b 0,0)

def penaltyCode (n : ℕ) := plus (pack (addr b 0) (stat b))
    (total n (fun k => pack (addr b k) (dyn b)))
def encodeTerms (n : ℕ) := plus (scale K₀ (penaltyCode b n))
    (swap (pack (addr b n) (sig b)))

theorem pr_penaltyCode : Primrec (penaltyCode b) :=
  pr_plus.comp (Primrec.const _) (pr_total (pr_pack (dyn b) (pr_addr b)))

theorem pr_encodeTerms : Primrec (encodeTerms b) :=
  pr_plus.comp ((pr_scale K₀).comp (pr_penaltyCode b))
    (pr_swap.comp (pr_pack (sig b) (pr_addr b)))

def liftControl (k : ℕ) (h : k + m ≤ n) : Control b m → Control b n :=
  Sum.map (fun i => ⟨k+i.val, by omega⟩) id

theorem step_map (j : Control b m → Control b n) (a : Control b m) (t : Fin 128)
    (h : (code b m a).map j = code b n (j a)) :
    (slow (code b m) (a,t)).map (Prod.map j id) =
      slow (code b n) (j a,t) := by
  unfold slow
  dsimp only
  rw [← h]
  split
  · cases code b m a <;> rfl
  · rfl

theorem const_part (i : Control b 0) (n : ℕ) :
    (code b 0 i).map (liftControl b 0 (by omega : 0 + 0 ≤ n)) =
      code b n (liftControl b 0 (by omega : 0 + 0 ≤ n) i) := by
  rcases i with (i|(_|a))
  · have h : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    subst i
    rfl
  · rfl
  · change ((b.code a).map _).map _ = (b.code a).map _
    cases b.code a with
    | halt => rfl
    | stay i | add₂ i | add₃ i => cases i <;> rfl
    | test₂ i j | test₃ i j => cases i <;> cases j <;> rfl

theorem dynamic_part (i : Fin n) :
    (code b 1 (.inl 1)).map (liftControl b i.val (by omega : i.val + 1 ≤ n)) =
      code b n (.inl i.succ) := by
  rfl

def cost (x : Glyph b n → s.Var) (a : Control b n) :=
  ∑ t : Fin 128, score x (stateTerm b a t)

theorem penalty_split (x : Glyph b n → s.Var) :
    score x (Expand.penalty (letters _) (slow (code b n))) =
    score x (Expand.chip (letters (State b n)).toLabels) +
       ((∑ i : Fin (n+1), cost b x (.inl i)) + ∑ i : Option b.L, cost b x (.inr i)) := by
  rw [Expand.penalty, score_add,score_sum,Fintype.sum_prod_type,Fintype.sum_sum_type]
  rfl

theorem val_shift (x : Col (dims b n) → s.Var) (k : ℕ) (h : k + m ≤ n) (q : Form (Glyph b m)) :
    value x (pack (addr b k) q) =
      score ((x ∘ slot b) ∘ relabel (shift b k h)) q := by
  rw [val_pack]
  have he : read (dims b n) ∘ (addr b k (m:=m)) =
      slot b ∘ relabel (shift b k h) := funext (slot_shift b k h)
  rw [he]
  rfl

#print axioms pr_encodeTerms
end
end Bag.Effective

