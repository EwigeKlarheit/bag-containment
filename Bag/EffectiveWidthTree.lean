import Bag.EffectiveSubstitute

/- A rooted tree decomposition, described without choosing a graph library.
   A non-root node points to a node of strictly smaller rank. The local
   'meet' test says that two distinct bags containing v cannot both be
   tops of its support. Descent then gives running intersection. -/
namespace Bag.Raw.Width
noncomputable section
variable {I V R S P : Type} {a : R → Type} {b : S → Type} {k : ℕ}

structure Tree (bag : I → V → Prop) (k : ℕ) where
  root : I
  parent : I → I
  depth : I → ℕ
  bound : ∀ i, depth i ≤ k
  down : ∀ i, i ≠ root → depth (parent i) < depth i
  meet : ∀ i j v, i ≠ j → bag i v → bag j v →
    (i ≠ root ∧ bag (parent i) v) ∨ (j ≠ root ∧ bag (parent j) v)

namespace Tree
variable {bag : I → V → Prop} (t : Tree bag k)

def Step (v : V) (i j : I) : Prop :=
  i ≠ t.root ∧ t.parent i = j ∧ bag i v ∧ bag j v

/-- The bags through v all reach one common top, staying in the support. -/
theorem running (v : V) (h : ∃ i, bag i v) :
    ∃ r, bag r v ∧ ∀ i, bag i v → Relation.ReflTransGen (t.Step v) i r := by
  classical
  have ex : ∃ n, ∃ i, bag i v ∧ t.depth i = n := by
    obtain ⟨i,hi⟩ := h
    exact ⟨_,i,hi,rfl⟩
  obtain ⟨r,hr,er⟩ := Nat.find_spec ex
  refine ⟨r,hr,?_⟩
  have top : ¬ (r ≠ t.root ∧ bag (t.parent r) v) := by
    rintro ⟨nr,hp⟩
    exact Nat.find_min ex (er ▸ t.down r nr) ⟨_,hp,rfl⟩
  intro i hi
  induction i using WellFounded.induction (measure t.depth).wf with
  | h i ih =>
    by_cases eq : i = r
    · rw [eq]
    obtain ⟨ne,up⟩ := (t.meet i r v eq hi hr).resolve_right top
    exact .head ⟨ne,rfl,hi,up⟩ (ih _ (t.down i ne) up)

end Tree

def occ (u : Atom a V) (v : V) : Prop := ∃ i, u.args i = v

def pair (x y z : ∀ r, a r) (u : Atom a V) (s : Bool) (v : V) : Prop :=
  v = u.args (y u.sym) ∨ v = u.args (if s then z u.sym else x u.sym)

/-- This checks actual occurrences, not a deduplicated set: a binary
    scope may appear twice and both copies are retained. -/
def Join (l : Body a V) (x y z : ∀ r, a r) (k : ℕ) : Prop :=
  (∀ r i, i = x r ∨ i = y r ∨ i = z r) ∧
  (∀ u ∈ l, Function.Injective u.args) ∧
  ∃ t : Tree (fun i => occ (l.get i)) k,
    ∀ i, i ≠ t.root → ∃ s d : Bool, ∀ v, occ (l.get i) v →
      occ (l.get (t.parent i)) v →
      pair x y z (l.get i) s v ∧ pair x y z (l.get (t.parent i)) d v

def Piece (o : Open b P) (x y z : P) (k : ℕ) : Prop :=
  ∀ side : Bool, ∃ (J : Type) (_ : Finite J) (f : J → Atom b (P ⊕ o.Y))
    (t : Tree (fun i => occ (f i)) k),
    (∀ u, u ∈ o.body ↔ ∃ i, f i = u) ∧ Function.Injective f ∧
    occ (f t.root) (.inl y) ∧ occ (f t.root) (.inl (if side then z else x)) ∧
    ∀ s : Bool, ∃ j, occ (f j) (.inl y) ∧ occ (f j) (.inl (if s then z else x))

/-- Join tree for a duplicate-free query. Its nodes are exactly its atoms.
    The enumerator can be an arbitrary bijective numbering of the body. -/
def Acyclic (l : Body a V) (k : ℕ) : Prop :=
  l.Nodup ∧ ∃ (J : Type) (_ : Finite J) (f : J → Atom a V),
    (∀ u, u ∈ l ↔ ∃ i, f i = u) ∧ Function.Injective f ∧
    Nonempty (Tree (fun i => occ (f i)) k)

def TreeWidth (l : Body a V) (w : ℕ) : Prop :=
  ∃ (J : Type) (_ : Finite J) (B : J → Finset V) (k : ℕ),
    Nonempty (Tree (fun i v => v ∈ B i) k) ∧
    (∀ i, (B i).card ≤ w + 1) ∧ (∀ v, ∃ i, v ∈ B i) ∧
    ∀ u ∈ l, ∃ i, ∀ j, u.args j ∈ B i

#print axioms Tree.running
end
end Bag.Raw.Width
