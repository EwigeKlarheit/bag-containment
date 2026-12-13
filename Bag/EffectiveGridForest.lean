import Bag.EffectiveGridRegular
import Bag.EffectiveWidthForest

/- An open forest carries two invariants: every public name actually
   used belongs to the anchor, and the private branches form a bounded
   height join tree when a placeholder copy of the anchor is added. -/
namespace Bag.Effective.Mesh.Grid
open Raw
open Width (occ Forest Link)
open scoped Classical
noncomputable section

variable {U V W J I : Type} {k m : ℕ}

structure Anchored (a : Atom ar V) (o : Open ar V) (k : ℕ) : Prop where
  uses : ∀ v, Body.Uses o.body (.inl v) → occ a v
  tree : Forest first middle last (a.rename Sum.inl) o.body k

def Port (a : Atom ar U) (b : Atom ar V) (f : U → V) :=
  ∃ s d : Bool, ∀ i u, b.args i = f u →
    Width.pair first middle last a s u ∧ Width.pair first middle last b d (b.args i)

theorem Port.occurs {a : Atom ar U} {b : Atom ar V} {f : U → V} (h : Port a b f)
    {u : U} (hb : occ b (f u)) : occ a u := by
  obtain ⟨s,d,p⟩ := h
  obtain ⟨i,hi⟩ := hb
  rcases (p i u hi).1 with e|e <;> exact ⟨_,e.symm⟩

theorem Port.link {a : Atom ar U} {b : Atom ar V} {f : U → V} (h : Port a b f) :
    Link first middle last (a.rename f) b := by
  obtain ⟨s,d,p⟩ := h
  refine ⟨s,d,?_⟩
  rintro _ ⟨j,rfl⟩ ⟨i,hi⟩
  obtain ⟨h₁,h₂⟩ := p i (a.args j) hi
  rw [hi] at h₂
  exact ⟨h₁.imp (congrArg f) (congrArg f), h₂⟩

theorem lift_link {a b : Atom ar V} (p : Link first middle last a b)
    {f : V → W} (inj : Function.Injective f) :
    Link first middle last (a.rename f) (b.rename f) := by
  obtain ⟨s,d,p⟩ := p
  refine ⟨s,d,?_⟩
  rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
  obtain ⟨h₁,h₂⟩ := p _ ⟨i,rfl⟩ ⟨j,inj hj⟩
  exact ⟨h₁.imp (congrArg f) (congrArg f), h₂.imp (congrArg f) (congrArg f)⟩

theorem unmap {l : Body ar V} {f : V → W} {w : W}
    (h : Body.Uses (l.map (Atom.rename f)) w) :
    ∃ v, Body.Uses l v ∧ f v = w := by
  obtain ⟨a,ha,i,e⟩ := h
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact ⟨_,⟨_,hb,i,rfl⟩,e⟩

namespace Anchored
variable {a : Atom ar U} {u v : Atom ar V} {o p : Open ar V}

theorem unit : Anchored u (Open.unit ar V) k :=
  ⟨fun _ h => by obtain ⟨_,ha,_⟩ := h; exact (List.not_mem_nil ha).elim, Forest.nil⟩

theorem mono (h : Anchored u o k) (le : k ≤ m) : Anchored u o m :=
  ⟨h.uses,h.tree.mono le⟩

theorem join (h : Anchored u o k) (g : Anchored u p k) : Anchored u (o.join p) k := by
  constructor
  · rintro w ⟨a,ha,hw⟩
    rcases List.mem_append.mp ha with hl|hr
    · obtain ⟨x,hx,he⟩ := unmap (w:=.inl w) ⟨_,hl,hw⟩
      cases x with
      | inl i => obtain rfl := Sum.inl.inj he; exact h.uses _ hx
      | inr i => cases he
    · obtain ⟨x,hx,he⟩ := unmap (w:=.inl w) ⟨_,hr,hw⟩
      cases x with
      | inl i => obtain rfl := Sum.inl.inj he; exact g.uses _ hx
      | inr i => cases he
  · have l := h.tree.rename (Function.injective_id.sumMap (@Sum.inl_injective o.Y p.Y))
    have r := g.tree.rename (Function.injective_id.sumMap (@Sum.inr_injective o.Y p.Y))
    refine l.append r ?_
    intro w hl hr
    obtain ⟨x,hx,rfl⟩ := unmap hl
    obtain ⟨y,_,he⟩ := unmap hr
    cases x with
    | inl i =>
      obtain ⟨j,e⟩ := h.uses i hx
      exact ⟨j,congrArg Sum.inl e⟩
    | inr i => cases y <;> cases he

theorem power (h : Anchored u o k) (n : ℕ) : Anchored u (o.power n) k := by
  induction n with
  | zero => exact unit
  | succ _ ih => exact h.join ih

theorem each {f : J → Open ar V} (h : ∀ j, Anchored u (f j) k) (l : List J) :
    Anchored u (Open.each f l) k := by
  induction l with
  | nil => exact unit
  | cons i _ ih => exact (h i).join ih

theorem support (h : Anchored v o k) (x : V)
    (hx : Body.Uses (Grid.lead v o).body (.inl x)) : occ v x := by
  obtain ⟨b,hb,i,e⟩ := hx
  rcases List.mem_cons.mp hb with rfl|hb
  · exact ⟨i,Sum.inl.inj e⟩
  · exact h.uses _ ⟨_,hb,i,e⟩

theorem attach (h : Anchored v o k) {f : U → V} (e : Port a v f) :
    Forest first middle last ((a.rename f).rename Sum.inl) (Grid.lead v o).body (k+1) := by
  refine h.tree.cons ?_ (lift_link e.link Sum.inl_injective)
  rintro _ hw ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := h.uses _ hw
  exact ⟨j,congrArg Sum.inl hj⟩

theorem lead (h : Anchored v o k) (e : Port u v id) :
    Anchored u (Grid.lead v o) (k+1) :=
  ⟨fun _ hw => e.occurs (h.support _ hw), h.attach e⟩

theorem single (e : Port u v id) : Anchored u (Grid.single v) (k+1) :=
  unit.lead e

theorem bind [Fintype J] {o : Open ar (V ⊕ J)} {v : Atom ar (V ⊕ J)}
    (h : Anchored v o k) (e : Port u v Sum.inl) :
    Anchored u (Grid.bind (Grid.lead v o)) (k+1) := by
  constructor
  · intro w hw
    obtain ⟨x,hx,he⟩ := unmap hw
    have eq : x = .inl (.inl w) := (Equiv.sumAssoc V J o.Y).injective he
    rw [eq] at hx
    exact e.occurs (h.support _ hx)
  · exact (h.attach e).rename (Equiv.sumAssoc V J o.Y).injective

theorem close [Fintype V] (h : Anchored u o k) (reg : (Grid.lead u o).close.Regular) :
    Width.Join (Grid.lead u o).close.body first middle last k :=
  h.tree.join cover reg

end Anchored

local macro "port" c:term : tactic => `(tactic|
  (refine ⟨$c,false,?_⟩
   intro i w e
   first | change Bool at i | change Fin 3 at i
   fin_cases i <;> cases e <;> constructor <;> (first | exact Or.inl rfl | exact Or.inr rfl)))


variable (b : Plan I W) (idx : List I → ℕ)
variable (t s c r : V)

theorem forest_pick : Anchored (T t r) (rPick t r) 1 :=
  Anchored.unit.bind (by port false)

theorem forest_diag : Anchored (mark t s c) (rDiag b s) 2 :=
  ((forest_pick _ _).power _).bind (by port false)

theorem forest_pull : Anchored (T t r) (rPull t r) 2 :=
  (Anchored.unit.bind (by port true)).bind (by port false)

theorem forest_push : Anchored (T t r) (rPush r) 2 :=
  (Anchored.unit.bind (by port true)).bind (by port false)

theorem forest_P (z : V) (l : List I) : Anchored (M r t z) (rP idx t z l) 2 :=
  ((Anchored.single (by port false)).power _).lead (by port true)

theorem forest_chain (l : List I) : Anchored (T t r) (rChain idx r l) 3 := by
  unfold rChain rN
  apply Anchored.bind
  · apply Anchored.join
    · exact (Anchored.single (by port false)).power _
    · exact ((Anchored.single (by port false)).power _).bind (by port false)
  · port false

theorem forest_plus (l : List I) : Anchored (T t r) (rPlus b idx t r l) 3 := by
  unfold rPlus
  apply Anchored.join
  · apply Anchored.join
    · unfold rP
      exact ((Anchored.single (by port false)).power _).bind (by port false)
    · apply Anchored.power
      exact (forest_P idx _ _ _ _).bind (by port false)
  · exact (((forest_pull t r).mono (by decide : 2 ≤ 3)).power _).power _

theorem forest_minus (l : List I) : Anchored (T t r) (rMinus b idx t r l) 3 := by
  unfold rMinus
  apply Anchored.join
  · apply Anchored.join
    · exact forest_chain idx t r l
    · unfold rN
      apply Anchored.power
      exact ((Anchored.single (by port false)).power _).bind (by port false)
  · apply Anchored.power
    apply Anchored.join
    · exact Anchored.unit.bind (by port false)
    · exact ((forest_push t r).mono (by decide : 2 ≤ 3)).power _

theorem forest_right : Anchored (mark t s c) (rRight b idx t) 4 := by
  unfold rRight rRoots
  apply Anchored.bind
  · apply Anchored.join
    · apply Anchored.join
      · apply Anchored.join
        · exact (Anchored.single (by port false)).power _
        · exact ((((forest_pick _ _).mono (by decide : 1 ≤ 3)).power _).power _)
      · exact Anchored.each (forest_plus b idx _ _) _
    · exact Anchored.each (forest_minus b idx _ _) _
  · port false

theorem forest_square : Anchored (mark t s c) (rSquare c) 2 :=
  (Anchored.single (by port false)).bind (by port true)

theorem forest_branch : Anchored (mark t s c) (rBranch b idx t s c) 4 := by
  have hd := (forest_diag b t s c).mono (by decide : 2 ≤ 4)
  have hs := (forest_square t s c).mono (by decide : 2 ≤ 4)
  exact ((hd.join hs).join (hd.power _)).join (forest_right b idx _ _ _)

theorem join_rhs : Width.Join (rhs b idx).body layout.x layout.y layout.z 4 :=
  (forest_branch b idx _ _ _).close (regular_rhs b idx)

#print axioms join_rhs
end
end Bag.Effective.Mesh.Grid
