import Bag.RawSafe
import Bag.MarkStar

/- Marked pure CQs. The two shared variables are false (the main tag t)
   and true (the auxiliary tag b). Every former A gets t as a new leading
   column. All B atoms are unchanged. The root link uses both tags. -/
namespace Bag.Raw.Marked
open Form Finset
open scoped Classical
noncomputable section
variable {I D V : Type}

abbrev Sig (I : Type) := Bool ⊕ Raw.R I

def ar : Sig I → Type
  | .inl false => Bool
  | .inl true => Unit
  | .inr none => Unit ⊕ I
  | .inr (some S) => ↥S

instance [Fintype I] (r : Sig I) : Fintype (ar r) := by
  rcases r with (_|_)|(_|S)
  · exact inferInstanceAs (Fintype Bool)
  · exact inferInstanceAs (Fintype Unit)
  · exact inferInstanceAs (Fintype (Unit ⊕ I))
  · exact inferInstanceAs (Fintype ↥S)

def tagAtom : Atom (Raw.ar (I:=I)) V → Atom (ar (I:=I)) (Bool ⊕ V)
  | ⟨none,f⟩ => ⟨.inr none,Sum.elim (fun _ => .inl false) (fun i => .inr (f i))⟩
  | ⟨some S,f⟩ => ⟨.inr (some S),fun i => .inr (f i)⟩

def tagged (q : CQ (Raw.ar (I:=I))) : Open (ar (I:=I)) Bool where
  Y := q.V
  body := q.body.map tagAtom

def link : Open (ar (I:=I)) Bool where
  Y := Empty
  body := [⟨.inl false,Sum.inl⟩]

def unary : Open (ar (I:=I)) Bool where
  Y := Empty
  body := [⟨.inl true,fun _ => Sum.inl false⟩,⟨.inl true,fun _ => Sum.inl true⟩]

def square : Open (ar (I:=I)) Bool where
  Y := Unit
  body := [⟨.inl true,Sum.inr⟩,⟨.inl true,Sum.inr⟩]

variable [Fintype I]

def extra : Open (ar (I:=I)) Bool where
  Y := I
  body := [⟨.inr none,Sum.elim (fun _ => Sum.inl true) Sum.inr⟩]

variable (F : Form I)

def left : CQ (ar (I:=I)) :=
  (((link.join extra).join unary).join (tagged (Raw.left F))).close

def right : CQ (ar (I:=I)) :=
  ((((link.join extra).join square).join (extra.power F.copies)).join (tagged (Raw.right F))).close

end
end Bag.Raw.Marked
