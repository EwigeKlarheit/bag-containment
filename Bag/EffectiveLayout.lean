import Bag.EffectiveNetwork
import Bag.EffectiveHub
import Bag.EffectiveOpPrim

/- Explicit finite port numbering. An envelope is any list of
   (symbol,arity) pairs covering the schema; extra entries are harmless. -/
namespace Bag.Effective.Flat
open Encodable Raw Corridor
open scoped Classical
noncomputable section
variable {R : Type} {a : R → Type}

abbrev Envelope := List (ℕ × ℕ)

def Covers (s : Schema a) (e : Envelope) := ∀ r, (s.sym r,(s.pos r).seq.length) ∈ e

def capacity (e : Envelope) :=
  (e.flatMap fun r => (List.range r.2).map fun i => encode (r.1,i)).sum

theorem pr_capacity : Primrec capacity := by
  have pr : Primrec fun e : Envelope =>
      e.flatMap fun r => (List.range r.2).map fun i => encode (r.1,i) :=
    Primrec.list_flatMap Primrec.id
      (Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.encode.comp
          ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)).to₂).to₂
  refine (Primrec.list_foldr pr (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq ?_
  intro e; simp [capacity,List.sum_eq_foldr]

def serial (s : Schema a) (p : Σ r, a r) :=
  encode (s.sym p.1,(s.pos p.1).seq.idxOf p.2)

theorem serial_inj (s : Schema a) : Function.Injective (serial s) := by
  rintro ⟨r,i⟩ ⟨t,j⟩ h
  have e := encode_injective h
  have eq : r = t := s.inj (congrArg Prod.fst e)
  subst t
  have ij : i = j := (List.idxOf_inj ((s.pos r).all i)).mp (congrArg Prod.snd e)
  rw [ij]

theorem serial_le (s : Schema a) (e : Envelope) (h : Covers s e) (p : Σ r, a r) :
    serial s p ≤ capacity e := by
  apply List.le_sum_of_mem
  refine List.mem_flatMap.mpr ⟨_,h p.1,List.mem_map.mpr ⟨_,?_,rfl⟩⟩
  exact List.mem_range.mpr (List.idxOf_lt_length_iff.mpr ((s.pos p.1).all p.2))

def layout (s : Schema a) (e : Envelope) (h : Covers s e)
    (pos : ∀ r, Nonempty (a r)) (k : ℕ) : Layout a where
  h := k
  b := capacity e
  tag :=
    ⟨fun p => ⟨serial s p,Nat.lt_succ_of_le (serial_le s e h p)⟩,
     fun _ _ eq => serial_inj s (congrArg Fin.val eq)⟩
  ports := fun r => (s.pos r).seq
  all := fun r => (s.pos r).all
  positive := pos

def bin : Schema binary where
  sym := fun _ => 0
  inj := fun _ _ _ => rfl
  pos := fun _ => ⟨[false,true],by simp,by intro i; cases i <;> simp⟩

def cap (s : Schema a) : Schema (Hub.ar a) where
  sym := s.sym
  inj := s.inj
  pos := fun r => {
    seq := .inl () :: (s.pos r).seq.map Sum.inr
    nd := List.nodup_cons.mpr ⟨by simp, (s.pos r).nd.map Sum.inr_injective⟩
    all := by
      rintro (⟨⟩|i)
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem ((s.pos r).all i)) }

def augment (e : Envelope) : Envelope := e.map (fun p => (p.1,p.2+1))

theorem cap_covers (s : Schema a) (e : Envelope) (h : Covers s e) :
    Covers (cap s) (augment e) := by
  intro r
  refine List.mem_map.mpr ⟨_,h r,?_⟩
  simp [cap]

#print axioms pr_capacity
#print axioms serial_inj
#print axioms cap_covers
end
end Bag.Effective.Flat
