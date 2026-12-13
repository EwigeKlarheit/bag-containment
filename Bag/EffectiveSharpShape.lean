import Bag.EffectiveJBound
import Bag.EffectiveTriplePrint
import Bag.EffectiveTripleLock
import Bag.EffectiveWidthCorridor
import Bag.EffectiveWidthJ

namespace Bag.Raw.Corridor
open scoped Classical
noncomputable section
variable {R : Type} {a : R → Type}

theorem connected_source (m : Layout a) (q : CQ a) (hc : Triple.Connected q.body) :
    Connected (Gadget.expand (branch m) q).body := by
  let f := fun t : Raw.Atom a q.V => Gadget.wire (branch m t.sym) t.args
  let C := fun (t : Raw.Atom a q.V) (x : q.V → Bool) =>
    ∀ i j, x (t.args i) = x (t.args j)
  obtain ⟨⟨v⟩,all⟩ := hc
  refine ⟨⟨Sum.inl v⟩,?_⟩
  intro x e
  have h := lock_each f q.body C (lock_piece m) (x ∘ Sum.inl) (x ∘ Sum.inr) (by
    have eq : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext v; cases v <;> rfl
    rw [eq]
    exact e)
  have eq (u : q.V) : x (.inl u) = x (.inl v) := all _ h.1 u v
  have k (u : (Gadget.expand (branch m) q).V) : x u = x (.inl v) := by
    rcases u with i|j
    · exact eq i
    · exact h.2 _ eq j
  exact fun u w => (k u).trans (k w).symm

theorem source_shape (g : ℕ) (m : Layout a) (hm : g < m.h) (q : CQ a)
    (hc : Triple.Connected q.body) (ne : ∃ i j : q.V, i ≠ j) :
    Shape g (Gadget.expand (branch m) q) := by
  let p := Gadget.expand (branch m) q
  have c := connected_source m q hc
  obtain ⟨s,h⟩ := paint_expand m (by omega) q
  obtain ⟨i,j,e⟩ := ne
  refine ⟨Connected.safe c ⟨.inl i,.inl j,fun z => e (Sum.inl.inj z)⟩,c,h.nd,
    fun _ _ => h.asymmetric,fun x f => h.asymmetric f f,
    ⟨fun v => ⟨(s v).l, Nat.lt_succ_of_le (s v).height⟩,fun _ _ f => (h.up f).1⟩,
    fun _ _ _ _ => h.no_three,?_⟩
  exact fun k hk f b t => lt_of_le_of_lt (by unfold len; omega) (h.girth k hk f b t)

#print axioms source_shape
end
end Bag.Raw.Corridor

namespace Bag.Effective.Sharp
open Raw Corridor Flat
open scoped Classical
noncomputable section

variable {R : Type} {a : R → Type} [Fintype R] [∀ r, Fintype (a r)]

def ports (s : Schema a) (pos : ∀ r, Nonempty (a r)) (g : ℕ) : Layout a where
  h := g + 1
  b := Fintype.card (Σ r, a r)
  tag := ⟨fun v => (Fintype.equivFin (Σ r,a r) v).castSucc,
    fun _ _ h => (Fintype.equivFin _).injective (Fin.ext (congrArg (@Fin.val (Fintype.card (Σ r,a r)+1)) h))⟩
  ports := fun r => (s.pos r).seq
  all := fun r => (s.pos r).all
  positive := pos


variable (m : Layout a) (s : Schema a)

def draw (w : Pair) : Pair :=
  (0,Stencils.draw (branch m) s bin w.2.1,Stencils.draw (branch m) s bin w.2.2)

omit [∀ r, Fintype (a r)] in
theorem pr_draw : Primrec (draw m s) :=
  (Primrec.const 0).pair (((Stencils.pr_draw _ _ _).comp (Primrec.fst.comp Primrec.snd)).pair
    ((Stencils.pr_draw _ _ _).comp (Primrec.snd.comp Primrec.snd)))

omit [∀ r, Fintype (a r)] in
theorem drawn (q p : CQ a) (x : Names q.V) (y : Names p.V) {w : Pair}
    (h : w = (0,Flat.code s q x,Flat.code s p y)) :
    Flat.Real (Gadget.expand (branch m) q) (Gadget.expand (branch m) p) (draw m s w) := by
  obtain ⟨u,e⟩ := Stencils.draw_eq (branch m) s bin q x
  obtain ⟨v,f⟩ := Stencils.draw_eq (branch m) s bin p y
  exact ⟨u,v,by simp only [draw,h,e,f]⟩

#print axioms drawn
#print axioms pr_draw
end
end Bag.Effective.Sharp
