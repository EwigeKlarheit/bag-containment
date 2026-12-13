import Bag.EffectiveGridPrint

/- Public name 0 is the selected slice.  In a row the only private
   variables are the root and the enumerated roles; all references to
   a suffix are printed with the same role label. -/
namespace Bag.Effective.Mesh.Grid.Printer
open Raw
open Flat (Names Piece Term prints inLeft inRight)
open scoped Classical
noncomputable section
variable {I W V : Type}

def tag : Term := .inl 0
def root : Term := .inr (inLeft 0)
def name (i : ℕ) : Term := .inr (inRight i)
def elt (i : ℕ) := name (inLeft i)
def atName (l : List ℕ) := name (nodeTag l)

abbrev Block := Flat.Body Term

def labelled (n : ℕ) (t : Term) (l : List ℕ) : Block :=
  List.replicate (2 * nodeTag l) (n,[t,atName l]) ++ [(n+1,[t,atName l])]

def leafText (l : List ℕ) : Block :=
  labelled 6 tag l ++ l.map (fun i => (3,[atName l,elt i]))

def extend (i : ℕ) (z : List ℕ × Block) : List ℕ × Block :=
  (i::z.1, (4,[root,atName z.1,elt i]) ::
    (5,[atName z.1,elt i,atName (i::z.1)]) :: z.2)

def recText (l : List ℕ) := l.foldr extend ([],[(2,[tag,atName []])])

def twigText (l : List ℕ) : Block := labelled 8 root l ++ (recText l).2

def rowText (s : Sheet) : Piece :=
  (Flat.merge [0] s.1, ([(0,[tag,root])] ++
    s.1.map (fun w => (1,[root,tag,name w]))) ++
    s.2.1.flatMap leafText ++ s.2.2.flatMap twigText)

variable (b : Plan I W) (f : I → ℕ)

abbrev RowVars (W : Type) := Fin 3 ⊕ Unit ⊕ W
def role (w : W) : RowVars W := .inr (.inr w)
def rr : RowVars W := .inr (.inl ())
def tt : RowVars W := .inl 0

def rStamp := Flat.stamp schema
  (Sum.map (Flat.seqn 3).tag (Flat.plus Flat.unitMark b.names).tag)

theorem head_stamp : rStamp b (T tt rr) = (0,[tag,root]) := rfl

theorem role_stamp (w : W) :
    rStamp b (M rr tt (role w)) = (1,[root,tag,name (b.names.tag w)]) := rfl

theorem leaf_text (h : Tags b f) (l : List I) (hl : l ∈ b.pos) :
    leafText (l.map f) = (rLeaf b (idx b) role tt l).map (rStamp b) := by
  have e : idx b l = nodeTag (l.map f) := h.node l (.inr (.inl hl))
  have p0 : rStamp b (P0 tt (role (b.node l))) = (6,[tag,name (idx b l)]) := rfl
  have p1 : rStamp b (P1 tt (role (b.node l))) = (7,[tag,name (idx b l)]) := rfl
  have g (i : I) : rStamp b (G (role (b.node l)) (role (b.atom i))) =
      (3,[name (idx b l), name (b.names.tag (b.atom i))]) := rfl
  simp only [leafText, rLeaf, labelled, List.map_append, List.map_replicate, List.map_cons,
    List.map_nil, List.map_map, Function.comp_def, p0, p1, g, e, h.atom]
  rfl

theorem tree_text (h : Tags b f) (l : List I) (hl : ∃ z ∈ b.neg, l <:+ z) :
    recText (l.map f) = (l.map f, (rTree b role tt rr l).map (rStamp b)) := by
  induction l with
  | nil =>
    have e : rStamp b (B tt (role (b.node []))) = (2,[tag,name (b.names.tag (b.node []))]) := rfl
    rw [rTree,List.map_cons,e,h.node [] (.inl rfl)]
    rfl
  | cons i l ih =>
    obtain ⟨z,hz,hs⟩ := hl
    have ht := (List.suffix_cons i l).trans hs
    have a : rStamp b (K rr (role (b.node l)) (role (b.atom i))) =
        (4,[root,name (b.names.tag (b.node l)),name (b.names.tag (b.atom i))]) := rfl
    have c : rStamp b (L (role (b.node l)) (role (b.atom i)) (role (b.node (i::l)))) =
        (5,[name (b.names.tag (b.node l)),name (b.names.tag (b.atom i)),
          name (b.names.tag (b.node (i::l)))]) := rfl
    have step : recText ((i::l).map f) = extend (f i) (recText (l.map f)) := rfl
    rw [step,ih ⟨z,hz,ht⟩,rTree]
    simp only [List.map_append, List.map_cons, List.map_nil, a, c, h.atom,
      h.node l (.inr (.inr ⟨z,hz,ht⟩)), h.node (i::l) (.inr (.inr ⟨z,hz,hs⟩))]
    rfl

theorem twig_text (h : Tags b f) (l : List I) (hl : l ∈ b.neg) :
    twigText (l.map f) = (rTwig b (idx b) role tt rr l).map (rStamp b) := by
  have hs : ∃ z ∈ b.neg, l <:+ z := ⟨l,hl,List.suffix_refl _⟩
  have e : idx b l = nodeTag (l.map f) := h.node l (.inr (.inr hs))
  have n0 : rStamp b (N0 rr (role (b.node l))) = (8,[root,name (idx b l)]) := rfl
  have n1 : rStamp b (N1 rr (role (b.node l))) = (9,[root,name (idx b l)]) := rfl
  simp only [twigText, rTwig, labelled, List.map_append, List.map_replicate, List.map_cons,
    List.map_nil, n0, n1, e, tree_text b f h l hs]
  rfl

theorem row_ok [Fintype W] (h : Tags b f) :
    prints schema (Flat.seqn 3) (rRow b (idx b) 0) (rowText (input b f)) := by
  refine ⟨Flat.plus Flat.unitMark b.names, Prod.ext ?_ ?_⟩
  · exact (Flat.plus_names Flat.unitMark b.names).symm
  change (rowText (input b f)).2 = (rBody b (idx b) role tt rr).map (rStamp b)
  simp only [rowText,input,Flat.names,rBody,List.map_append,List.map_cons,List.map_nil,
    List.map_map,List.map_flatMap,List.flatMap_map,Function.comp_def,role_stamp,head_stamp]
  congr 1
  · congr 1
    exact List.flatMap_congr (leaf_text b f h)
  · exact List.flatMap_congr (twig_text b f h)

variable {A : Type} [Primcodable A] {x y z : A → Term}

theorem pr_name : Primrec name := Primrec.sumInr.comp Flat.pr_inRight
theorem pr_elt : Primrec elt := pr_name.comp Flat.pr_inLeft
theorem pr_atName : Primrec atName := pr_name.comp pr_nodeTag

theorem pr_bin (n : ℕ) (px : Primrec x) (py : Primrec y) :
    Primrec (fun a => (n,[x a,y a])) :=
  (Primrec.const n).pair (Primrec.list_cons.comp px (Primrec.list_cons.comp py (Primrec.const [])))

theorem pr_tri (n : ℕ) (px : Primrec x) (py : Primrec y) (pz : Primrec z) :
    Primrec (fun a => (n,[x a,y a,z a])) :=
  (Primrec.const n).pair (Primrec.list_cons.comp px
    (Primrec.list_cons.comp py (Primrec.list_cons.comp pz (Primrec.const []))))

theorem pr_labelled (n : ℕ) (t : Term) : Primrec (labelled n t) :=
  Primrec.list_append.comp
    (pr_copy (Primrec.nat_mul.comp (Primrec.const 2) pr_nodeTag)
      (pr_bin n (Primrec.const t) pr_atName))
    (Primrec.list_cons.comp (pr_bin (n+1) (Primrec.const t) pr_atName) (Primrec.const []))

theorem pr_leafText : Primrec leafText :=
  Primrec.list_append.comp (pr_labelled 6 tag)
    (Primrec.list_map Primrec.id
      (pr_bin 3 (pr_atName.comp Primrec.fst) (pr_elt.comp Primrec.snd)).to₂)

theorem pr_extend : Primrec₂ extend := by
  have l : Primrec fun p : ℕ × List ℕ × Block => p.1 :: p.2.1 :=
    Primrec.list_cons.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have z : Primrec fun p : ℕ × List ℕ × Block => atName p.2.1 :=
    pr_atName.comp (Primrec.fst.comp Primrec.snd)
  exact .mk <| l.pair (Primrec.list_cons.comp
    (pr_tri 4 (Primrec.const root) z (pr_elt.comp Primrec.fst))
    (Primrec.list_cons.comp (pr_tri 5 z (pr_elt.comp Primrec.fst) (pr_atName.comp l))
      (Primrec.snd.comp Primrec.snd)))

theorem pr_recText : Primrec recText :=
  Primrec.list_foldr Primrec.id (Primrec.const ([],[(2,[tag,atName []])]))
    (pr_extend.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

theorem pr_twigText : Primrec twigText :=
  Primrec.list_append.comp (pr_labelled 8 root) (Primrec.snd.comp pr_recText)

theorem pr_rowText : Primrec rowText :=
  (Flat.pr_merge.comp (Primrec.const [0]) Primrec.fst).pair
    (Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.const [(0,[tag,root])])
        ((Flat.pr_map (pr_tri 1 (Primrec.const root) (Primrec.const tag) pr_name)).comp Primrec.fst))
      (Primrec.list_flatMap (Primrec.fst.comp Primrec.snd) (pr_leafText.comp Primrec.snd).to₂))
    (Primrec.list_flatMap (Primrec.snd.comp Primrec.snd) (pr_twigText.comp Primrec.snd).to₂))

#print axioms row_ok
#print axioms pr_rowText
end
end Bag.Effective.Mesh.Grid.Printer
