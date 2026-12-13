import Bag.EffectiveEnvelope
import Bag.EffectiveHeight
namespace Bag.Effective.Flat
open Raw
noncomputable section

def boolMark : Names Bool where
  seq := [false,true]
  nd := by simp
  all := by intro b; cases b <;> simp
  tag := fun b => if b then 1 else 0
  inj := by rintro (_|_) (_|_) h <;> first | rfl | cases h

variable (d : Index)

def markSym : Marked.Sig (Col d) → ℕ
  | .inl b => boolMark.tag b
  | .inr r => sym d r + 2

def markSchema : Schema (Marked.ar (I:=Col d)) where
  sym := markSym d
  inj := by
    rintro ((_ | _)|x) ((_ | _)|y) e <;> first | rfl | exact congrArg Sum.inr ((signature d).inj (Nat.add_right_cancel e)) | cases e
  pos
    | .inl false => boolMark.toListing
    | .inl true => unitMark.toListing
    | .inr none => (cap (signature d)).pos none
    | .inr (some S) => (within d S).toListing

def stretch (r : ℕ × ℕ) := (r.1+2,if r.1 = 0 then r.2+1 else r.2)
def markTable : Envelope := (0,2) :: (1,1) :: (tableOf d).map stretch

theorem mark_cover : Covers (markSchema d) (markTable d) := by
  rintro ((_ | _)|r)
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,tableOf_spec d r,?_⟩))
    cases r
    · exact Prod.ext rfl (congrArg Nat.succ (List.length_map (as:=(grid d).seq) (Sum.inr (α:=Unit))).symm)
    · rfl

theorem pr_stretch : Primrec stretch :=
  (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)).pair
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
      (Primrec.succ.comp Primrec.snd) Primrec.snd)

theorem pr_markTable : Primrec markTable :=
  Primrec.list_cons.comp (Primrec.const (0,2))
   (Primrec.list_cons.comp (Primrec.const (1,1)) ((pr_map pr_stretch).comp pr_tableOf))

def banner (z : Atom ℕ) : Atom Term :=
  (z.1+2, if z.1 = 0 then .inl 0 :: z.2.map Sum.inr else z.2.map Sum.inr)

def headTag (q : Closed) : Piece := (q.1,q.2.map banner)
def ribbon : Piece := ([],[(0,[.inl 0,.inl 1])])
def pins : Piece := ([],[(1,[.inl 0]),(1,[.inl 1])])
def squared : Piece := ([0],[(1,[.inr 0]),(1,[.inr 0])])
def auxTag : Piece := (cells d,[(2,.inl 1 :: (cells d).map Sum.inr)])

theorem tag_spec (q : CQ (Raw.ar (I:=Col d))) (x : Names q.V) :
    prints (markSchema d) boolMark (Marked.tagged q) (headTag (render (signature d) q x)) := by
  refine ⟨x,?_⟩
  simp only [Marked.tagged,headTag,render,List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨(_|s),f⟩ _
  · change Col d → q.V at f
    change (2,Sum.inl 0 :: ((grid d).seq.map (x.tag ∘ f)).map Sum.inr) =
      ((2:ℕ),(Sum.inl () :: (grid d).seq.map Sum.inr : List (Unit ⊕ Col d)).map
        (Sum.map boolMark.tag x.tag ∘ Sum.elim (fun _ : Unit => .inl false)
          (fun i => .inr (f i))))
    rw [List.map_cons,List.map_map,List.map_map]
    rfl
  · change ((sym d (some s))+2,((within d s).seq.map (x.tag ∘ f)).map Sum.inr) = _
    rw [List.map_map]
    rfl

theorem aux_spec : prints (markSchema d) boolMark Marked.extra (auxTag d) := by
  refine ⟨grid d,?_⟩
  rw [auxTag,← grid_names]
  change (names (grid d),[(2,Sum.inl 1 :: (names (grid d)).map Sum.inr)]) =
    (names (grid d),[(2,(Sum.inl () :: (grid d).seq.map Sum.inr).map
      (Sum.map boolMark.tag (grid d).tag ∘ Sum.elim (fun _ : Unit => .inl true) Sum.inr))])
  rw [List.map_cons,List.map_map,names,List.map_map]
  rfl

theorem pow_spec {R P : Type} {a : R → Type} {s : Schema a} {u : Names P}
    {q : Open a P} {p : Piece} (h : prints s u q p) (i : ℕ) :
    prints s u (q.power i) ((List.replicate i p).foldr join blank) := by
  induction i with
  | zero => exact prints.blank
  | succ i ih =>
    rw [List.replicate_succ,List.foldr_cons,Open.power]
    exact h.join ih

#print axioms mark_cover
#print axioms tag_spec
#print axioms aux_spec
end
end Bag.Effective.Flat
