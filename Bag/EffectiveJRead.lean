import Bag.EffectiveJTower

namespace Bag.Effective.J
open Raw Corridor
open scoped Classical
noncomputable section

structure Graph (A : Type) where
  edge : A → A → Prop
  swap : ∀ x y, edge x y → edge y x
  irref : ∀ x, ¬edge x x

variable {A B : Type}

def table (g : Graph A) : Input binary A :=
  fun _ v => if g.edge (v false) (v true) then 1 else 0

def tile (g : Pattern A B) : Graph (Place A B) :=
  ⟨joined g,fun _ _ => turn g,no_loop g⟩

def stitch (p : V × V) : Arc (Bool ⊕ Inside) := ⟨(),ends (ports p.1) (ports p.2)⟩
def block : Open binary Bool where
  Y := Inside
  body := links.map stitch

def indicator : Gadget.Family binary binary := fun _ => block

theorem tile_weight (s : Pattern A B) (f : Bool ⊕ Inside → Place A B) :
    Body.wt block.body (table (tile s)) f = if ∃ b, f ∘ ports = lay s b then 1 else 0 := by
  have e : Body.wt block.body (table (tile s)) f =
      if ∀ p ∈ links, joined s (f (ports p.1)) (f (ports p.2)) then 1 else 0 := by
    unfold Body.wt block
    simp only [List.map_map]
    convert bool_prod links (fun p => joined s (f (ports p.1)) (f (ports p.2))) using 1
    split <;> rfl
  rw [e]
  apply if_congr _ rfl rfl
  constructor
  · intro h
    apply captured
    intro i j hij
    exact ((edges _ _).mp hij).elim (h (i,j)) (fun p => turn s (h (j,i) p))
  · rintro ⟨b,hb⟩ ⟨i,j⟩ hij
    exact ⟨b,i,j,(edges _ _).mpr (.inl hij),(congrFun hb i).symm,(congrFun hb j).symm⟩

variable (d : Input binary A)

abbrev Hit (d : Input binary A) := {v : Bool → A // d () v ≠ 0}

def system (ne : ∀ v, d () v ≠ 0 → v false ≠ v true) : Pattern A (Hit d) where
  p := Subtype.val
  ne := fun i => ne i.val i.property

variable (ne : ∀ v, d () v ≠ 0 → v false ≠ v true)

abbrev Target (d : Input binary A) := Place A (Hit d)

def valid (x : Bool → Target d) := ∃ b : Hit d, x = Sum.inl ∘ b.val

theorem unpack (x : Bool → Target d) (y : Inside → Target d) (b : Hit d) :
    Sum.elim x y ∘ ports = lay (system d ne) b ↔
      x = Sum.inl ∘ b.val ∧ y = fun i => Sum.inr (b,i) := by
  constructor
  · intro e
    constructor
    · funext i; cases i
      · exact congrFun e 0
      · exact congrFun e 3
    · funext i; simpa using congrFun e i.val
  · rintro ⟨rfl,rfl⟩; rfl

variable [Fintype A]
theorem value (x : Bool → Target d) :
    Gadget.read indicator (table (tile (system d ne))) () x = if valid d x then 1 else 0 := by
  unfold Gadget.read Open.eval
  dsimp only [indicator]
  simp only [tile_weight]
  split
  · rename_i h
    obtain ⟨b,hb⟩ := h
    let z : Inside → Target d := fun i => Sum.inr (b,i)
    refine (Finset.sum_eq_single (ι := block.Y → Target d) z ?_ ?_).trans ?_
    · intro y _ hy
      apply if_neg
      rintro ⟨u,hu'⟩
      obtain ⟨hu,hy'⟩ := (unpack d ne x y u).mp hu'
      have ub : u = b := Subtype.ext (funext fun i => Sum.inl.inj (congrFun (hu.symm.trans hb) i))
      subst u; exact hy hy'
    · simp
    · exact if_pos ⟨b,(unpack d ne x z b).mpr ⟨hb,rfl⟩⟩
  · rename_i h
    exact Finset.sum_eq_zero fun _ _ => if_neg (fun ⟨b,e⟩ => h ⟨b,((unpack d ne x _ _).mp e).1⟩)

theorem exact_tile (hd : IsSet d) :
    Gadget.Realizes Sum.inl d (Gadget.read indicator (table (tile (system d ne)))) := by
  refine ⟨Sum.inl_injective,?_,?_⟩
  · rintro ⟨⟩ x
    rw [value]
    split
    · rename_i h
      obtain ⟨b,hb⟩ := h
      have e : x = b.val := funext fun i => Sum.inl.inj (congrFun hb i)
      rw [e]
      exact le_antisymm (Nat.one_le_iff_ne_zero.mpr b.property) (hd _ _)
    · rename_i h
      by_contra z
      exact h ⟨⟨x,Ne.symm z⟩,rfl⟩
  · rintro ⟨⟩ x e i
    rw [value] at e
    have h : valid d x := by by_contra no; exact e (if_neg no)
    obtain ⟨b,rfl⟩ := h
    exact ⟨b.val i,rfl⟩

#print axioms tile_weight
#print axioms value
#print axioms exact_tile
end
end Bag.Effective.J
