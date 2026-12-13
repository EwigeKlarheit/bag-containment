import Bag.EffectiveBridge
import Bag.RawSafe

namespace Bag.Effective.Flat
open Raw Encodable
noncomputable section

abbrev Piece := List ℕ × Body Term
abbrev Closed := List ℕ × Body ℕ

variable {R A B P : Type} {a : R → Type}

def zero : Names Empty where
  seq := []
  nd := by simp
  all := fun i => Empty.elim i
  tag := Empty.elim
  inj := by rintro ⟨⟩

def inLeft (i : ℕ) := encode (.inl i : Term)
def inRight (i : ℕ) := encode (.inr i : Term)
def merge (l m : List ℕ) := l.map inLeft ++ m.map inRight

def plus (x : Names A) (y : Names B) : Names (A ⊕ B) where
  seq := x.seq.map Sum.inl ++ y.seq.map Sum.inr
  nd := by
    rw [List.nodup_append]
    refine ⟨x.nd.map Sum.inl_injective,y.nd.map Sum.inr_injective,?_⟩
    intro i hi j hj
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj
    simp
  all := by
    rintro (i|j)
    · exact List.mem_append_left _ (List.mem_map_of_mem (x.all i))
    · exact List.mem_append_right _ (List.mem_map_of_mem (y.all j))
  tag := fun i => encode (Sum.map x.tag y.tag i)
  inj := by
    intro i j h
    have e := encode_injective h
    cases i <;> cases j <;> simp [x.inj.eq_iff,y.inj.eq_iff] at e ⊢ <;> exact e

theorem plus_names (x : Names A) (y : Names B) :
    names (plus x y) = merge (names x) (names y) := by
  simp only [names,plus,merge,List.map_append,List.map_map]; rfl

def recolor (f : A → B) (b : Body A) : Body B := b.map (fun z => (z.1,z.2.map f))

def join (x y : Piece) : Piece :=
  (merge x.1 y.1,recolor (Sum.map id inLeft) x.2 ++ recolor (Sum.map id inRight) y.2)

def blank : Piece := ([],[])

def close (l : List ℕ) (x : Piece) : Code :=
  (merge l x.1,[],recolor (fun t => Sum.inl (encode t)) x.2)

def fresh (q : Closed) : Piece := (q.1,recolor Sum.inr q.2)
def fixed (q : Closed) : Piece := ([],recolor Sum.inl q.2)

def prints (s : Schema a) (u : Names P) (q : Open a P) (x : Piece) : Prop :=
  ∃ y : Names q.Y, x = (names y,q.body.map (stamp s (Sum.map u.tag y.tag)))

def render (s : Schema a) (q : CQ a) (u : Names q.V) : Closed :=
  (names u,q.body.map (stamp s u.tag))

variable {s : Schema a} {u : Names P} {q p : Open a P} {x y : Piece}

theorem prints.blank : prints s u (Open.unit a P) Flat.blank := ⟨zero,rfl⟩

theorem prints.fresh (r : CQ a) (v : Names r.V) :
    prints s u (Open.fresh P r) (Flat.fresh (render s r v)) := by
  refine ⟨v,?_⟩
  simp only [render,Flat.fresh,recolor,Open.fresh,List.map_map,Function.comp_def,stamp,
    Raw.Atom.rename]
  rfl

theorem prints.fixed (r : CQ a) (v : Names r.V) :
    prints s v (Open.fixed r) (Flat.fixed (render s r v)) := by
  refine ⟨zero,?_⟩
  simp only [render,Flat.fixed,recolor,Open.fixed,List.map_map,Function.comp_def,stamp,
    Raw.Atom.rename]
  rfl

theorem prints.join (hq : prints s u q x) (hp : prints s u p y) :
    prints s u (q.join p) (Flat.join x y) := by
  obtain ⟨i,rfl⟩ := hq
  obtain ⟨j,rfl⟩ := hp
  refine ⟨plus i j,?_⟩
  simp only [Flat.join,Open.join,recolor,plus_names,List.map_append,List.map_map,
    Function.comp_def,stamp,Raw.Atom.rename]
  congr 1
  congr 1
  · apply List.map_congr_left
    intro v _
    congr 1
    apply List.map_congr_left
    intro a _
    cases v.args a <;> rfl
  · apply List.map_congr_left
    intro v _
    congr 1
    apply List.map_congr_left
    intro a _
    cases v.args a <;> rfl

theorem prints.close [Fintype P] (hq : prints s u q x) :
    ∃ v : Names q.close.V, Flat.close (names u) x = code s q.close v := by
  obtain ⟨i,rfl⟩ := hq
  refine ⟨plus u i,?_⟩
  simp only [Flat.close,code,Open.close,recolor,plus_names,List.map_map,Function.comp_def,stamp]
  rfl

theorem prints.each (f : A → Open a P) (g : A → Piece) (l : List A)
    (h : ∀ v, prints s u (f v) (g v)) :
    prints s u (Open.each f l) ((l.map g).foldr Flat.join Flat.blank) := by
  induction l with
  | nil => exact prints.blank
  | cons i l ih => exact (h i).join ih

#print axioms prints.join
#print axioms prints.close
end
end Bag.Effective.Flat
