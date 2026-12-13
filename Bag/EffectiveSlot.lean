import Bag.EffectiveEncoding
import Bag.MachineCode
import Bag.Expansion

/- The shape of the finite control is constant except for a prefix
   0,...,n. The first coordinate of a variable name records the letter
   with that prefix collapsed to one state; the second records the index.
   All enumeration of an arbitrary finite type is confined to a FIXED
   alphabet, independent of n. -/
namespace Bag.Effective
open Reg Reg.Control
noncomputable section

def relabel {σ τ : Type} (f : σ → τ) : Letter σ → Letter τ
  | .x i => .x i
  | .unit i j => .unit i j
  | .T i j => .T i j
  | .T₂ i j => .T₂ i j
  | .T₃ i j => .T₃ i j
  | .G a c i j => .G a c i j
  | .Z i => .Z i
  | .D₂ r i => .D₂ r i
  | .D₃ r i => .D₃ r i
  | .X s i => .X (f s) i
  | .Y s j i => .Y (f s) j i
  | .R s j z i => .R (f s) j z i

variable (b : Block)
abbrev State (n : ℕ) := St (Control b n)
abbrev Glyph (n : ℕ) := Letter (State b n)
def width := Fintype.card (Glyph b 0)
def dims (n : ℕ) : Index := (width b,n)

variable {m n : ℕ}
def erase : State b m → State b 0 :=
  Prod.map (Sum.map (fun _ => 0) id) id

def num (a : Glyph b m) : Fin (width b) :=
  Fintype.equivFin _ (relabel (erase b) a)

def coord (k : ℕ) : Glyph b m → ℕ
  | .X (.inl i,_) _ => k + i.val
  | .Y (.inl i,_) _ _ => k + i.val
  | .R (.inl i,_) _ _ _ => k + i.val
  | _ => 0

def addr (k : ℕ) (a : Glyph b m) : Index := ((num b a).val,coord b k a)

theorem pr_addr (a : Glyph b m) : Primrec (fun k => addr b k a) := by
  apply Primrec.pair (Primrec.const _)
  cases a with
  | X s _ | Y s _ _ | R s _ _ _ =>
    rcases s with ⟨i|i,z⟩
    · exact Primrec.nat_add.comp Primrec.id (Primrec.const i.val)
    · exact Primrec.const 0
  | _ => exact Primrec.const 0

def put (k : Fin (n+1)) : State b 0 → State b n :=
  Prod.map (Sum.map (fun _ => k) id) id

def slot (a : Glyph b n) := read (dims b n) (addr b 0 a)
def restore (a : Col (dims b n)) : Glyph b n :=
  if h : a.1.val < width b then
    relabel (put b a.2) ((Fintype.equivFin (Glyph b 0)).symm ⟨a.1.val,h⟩)
  else .x 0

theorem restore_slot (a : Glyph b n) : restore b (slot b a) = a := by
  have hn : (slot b a).1.val = (num b a).val := min_eq_left (num b a).isLt.le
  rw [restore,dif_pos (hn ▸ (num b a).isLt)]
  have he : (⟨(slot b a).1.val, (by rw [hn]; exact (num b a).isLt)⟩ : Fin (width b)) =
      num b a := Fin.ext hn
  have e : (Fintype.equivFin (Glyph b 0)).symm
      ⟨(slot b a).1.val,by rw [hn]; exact (num b a).isLt⟩ = relabel (erase b) a :=
    (congrArg (Fintype.equivFin (Glyph b 0)).symm he).trans
      ((Fintype.equivFin (Glyph b 0)).symm_apply_apply _)
  refine (congrArg (relabel (put b (slot b a).2)) e).trans ?_
  cases a with
  | X s _ | Y s _ _ | R s _ _ _ =>
    rcases s with ⟨i|i,z⟩
    · simp [slot,read,dims,addr,coord,put,erase,relabel,min_eq_left (Nat.le_of_lt_succ i.isLt)]
    · rfl
  | _ => rfl

def shift (k : ℕ) (h : k + m ≤ n) : State b m → State b n :=
  Prod.map (Sum.map (fun i => ⟨k+i.val, by omega⟩) id) id

theorem slot_shift (k : ℕ) (h : k + m ≤ n) (a : Glyph b m) :
    read (dims b n) (addr b k a) = slot b (relabel (shift b k h) a) := by
  cases a with
  | X s _ | Y s _ _ | R s _ _ _ =>
    rcases s with ⟨i|i,z⟩
    · simp [addr,coord,slot,num,relabel,shift,erase]
    · rfl
  | _ => rfl

#print axioms pr_addr
#print axioms restore_slot
#print axioms slot_shift
end
end Bag.Effective

