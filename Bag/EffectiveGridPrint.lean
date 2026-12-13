import Bag.EffectiveGridSyntax
import Bag.EffectiveMeshPeaks
import Bag.EffectiveMarkSchema
import Bag.EffectiveDrawPrim

/- A numbered copy of the fixed schema. The Flat printer operates on
   public/private variable labels and never consults a database. -/
namespace Bag.Effective.Mesh.Grid
open Raw Encodable
open Flat (Names Piece Term prints front bury inLeft inRight)
open scoped Classical
noncomputable section
variable {V I W : Type}

def number : Sym → ℕ
  | .T => 0
  | .M => 1
  | .B => 2
  | .G => 3
  | .K => 4
  | .L => 5
  | .P0 => 6
  | .P1 => 7
  | .N0 => 8
  | .N1 => 9
  | .mark => 10
  | .factor => 11

def schema : Flat.Schema ar where
  sym := number
  inj := by intro x y h; cases x <;> cases y <;> first | rfl | cases h
  pos
    | .M | .K | .L | .mark => (Flat.seqn 3).toListing
    | .T | .B | .G | .P0 | .P1 | .N0 | .N1 | .factor => Flat.boolMark.toListing

abbrev Sheet := List ℕ × List (List ℕ) × List (List ℕ)

def input (b : Plan I W) (f : I → ℕ) : Sheet :=
  (Flat.names b.names, b.pos.map (List.map f), b.neg.map (List.map f))

def nodeTag (l : List ℕ) := inRight (encode l)

structure Tags (b : Plan I W) (f : I → ℕ) : Prop where
  atom : ∀ i, b.names.tag (b.atom i) = inLeft (f i)
  node : ∀ l, l = [] ∨ l ∈ b.pos ∨ (∃ z ∈ b.neg, l <:+ z) →
    b.names.tag (b.node l) = nodeTag (l.map f)

theorem pr_nodeTag : Primrec nodeTag := Flat.pr_inRight.comp Primrec.encode

namespace Printer

def head (u : Names V) (a : Atom ar V) (p : Piece) : Piece :=
  (p.1, Flat.stamp schema (Sum.inl ∘ u.tag) a :: p.2)

def pw (p : Piece) (n : ℕ) := (List.replicate n p).foldr Flat.join Flat.blank

def fixedNames (V : Type) [Fintype V] : Names V where
  seq := Finset.univ.toList
  nd := Finset.nodup_toList _
  all := by simp
  tag := fun v => (Fintype.equivFin V v).val
  inj := Fin.val_injective.comp (Fintype.equivFin V).injective

/- Only used for constant fragments: their private types and all their
   public positions are fixed before taking any input. -/
def fixed (u : Names V) (o : Open ar V) : Piece :=
  let y := fixedNames o.Y
  (Flat.names y, o.body.map (Flat.stamp schema (Sum.map u.tag y.tag)))

variable {u : Names V} {o : Open ar V} {p : Piece}

theorem fixed_ok (u : Names V) (o : Open ar V) : prints schema u o (fixed u o) :=
  ⟨fixedNames _,rfl⟩

theorem head_ok (a : Atom ar V) (h : prints schema u o p) :
    prints schema u (lead a o) (head u a p) := by
  obtain ⟨y,rfl⟩ := h
  exact ⟨y,rfl⟩

theorem pw_ok (h : prints schema u o p) (n : ℕ) :
    prints schema u (o.power n) (pw p n) := Flat.pow_spec h n

theorem bind_ok {q : Open ar (V ⊕ Unit)}
    (h : prints schema (front u) q p) :
    prints schema u (bind q) (bury p) := by
  obtain ⟨y,rfl⟩ := h
  refine ⟨Flat.plus Flat.unitMark y,?_⟩
  simp only [Flat.bury,bind,Flat.recolor,List.map_map]
  refine Prod.ext ?_ ?_
  · exact (Flat.plus_names Flat.unitMark y).symm
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply,Flat.stamp,Atom.rename,List.map_map]
  congr 1
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_apply]
  cases a.args b with
  | inl v => cases v <;> rfl
  | inr i => rfl

theorem each_ok {J : Type} (L : List J) (f : J → Open ar V) (g : J → Piece)
    (h : ∀ j ∈ L, prints schema u (f j) (g j)) :
    prints schema u (Open.each f L) ((L.map g).foldr Flat.join Flat.blank) := by
  induction L with
  | nil => exact prints.blank
  | cons j l ih =>
    exact (h j List.mem_cons_self).join (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem pr_head (u : Names V) (a : Atom ar V) : Primrec (head u a) :=
  Primrec.fst.pair (Primrec.list_cons.comp (Primrec.const _) Primrec.snd)

theorem pr_pw : Primrec₂ pw := .mk (Flat.pr_fold.comp (pr_copy Primrec.snd Primrec.fst))

end Printer
#print axioms schema
#print axioms Printer.bind_ok
end
end Bag.Effective.Mesh.Grid
