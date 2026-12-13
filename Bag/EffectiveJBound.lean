import Bag.EffectiveJHard
import Bag.EffectiveSupport

/- Count an unordered edge once: the support of a symmetric, irreflexive
   zero-one table counts its two ordered versions. -/
namespace Bag.Effective.Flat
open Raw Corridor J Reg Reg.Control Form
open scoped Classical
noncomputable section

def edgeCount {D : Type} [Fintype D] (g : Graph D) := (support (table g)).card / 2

def Demanding (n : ℕ) (w : Pair) : Prop :=
  ¬Compared w ∧ ∃ (q p : CQ binary) (l : Bright q) (r : Bright p), Real q p w ∧
    ∀ (D : Type) [Fintype D] (g : Graph D),
      homs (frame p r) g < homs (frame q l) g →
        n < Fintype.card D ∧ n < edgeCount g

theorem costly_graph (n : ℕ) (w : Pair) (hn : 2 ≤ n) (h : DirectedPair 0 w) (k : Heavy n w)
    (bad : ¬Compared (mirror w)) :
    Demanding ((n-2)/4) (mirror w) := by
  obtain ⟨q,p,hh,hq,hp⟩ := h
  have l := bright _ hq
  have r := bright _ hp
  refine ⟨bad,_,_,l,r,hh.mirror,?_⟩
  obtain ⟨x,y,rfl⟩ := hh
  intro D _ g e
  rw [hom_count,hom_count] at e
  have big (B : Type) [Fintype B] (d : Input binary B)
      (gap : (decorate p).eval d < (decorate q).eval d) : n < Fintype.card B := by
    rw [decorate,decorate,Gadget.eval_expand,Gadget.eval_expand] at gap
    exact card_of_heavy _ q p x y n k _ gap
  have sz := big D (table g) e
  rw [← Gadget.exact_count _ r.safe (supports (table g)),
      ← Gadget.exact_count _ l.safe (supports (table g))] at e
  have act := big _ _ e
  have sz' := active_le (table g) 2 (by rintro ⟨⟩; exact Fintype.card_bool.le)
  unfold edgeCount
  omega

theorem mirror_tall (b : Block) (n t : ℕ) (e : Stops (Reg.Control.code b n) (beginAt b n))
    (runs : Long b n t) :
    let w := mirror (tall 0 (query b n))
    Undirected w ∧ Demanding ((floorSize t - 2) / 4) w ∧
      ∀ (D : Type) [Fintype D] (g : Graph D),
        (decorate (wide 0 (query b n).1 (markRight (query b n)))).eval (table g) <
        (decorate (wide 0 (query b n).1 (markLeft (query b n)))).eval (table g) →
          floorSize t < Fintype.card D := by
  let z := query b n
  have h := mark_standard b n
  have l := not_empty (markLeft z) h.1.1 (.inl false)
  have r := not_empty (markRight z) h.2.1 (.inl false)
  obtain ⟨ok,law⟩ := picture_compare _ _ (mark_cover z.1) (markLeft z) (markRight z)
    h.1.1 h.2.1 l r h.1.2.1 h.2.2.1 (tall_real 0 z)
  obtain ⟨shape',heavy⟩ := tall_bound 0 b n t e runs
  have size : 2 ≤ floorSize t := by
    unfold floorSize
    exact Nat.le_self_pow (by positivity) _
  refine ⟨ok,costly_graph _ _ size shape' heavy (fun yes =>
    mark_counterexample b n e (fun D _ d _ => (law.mp yes) D d)),?_⟩
  intro D _ g gap
  rw [decorate,decorate,Gadget.eval_expand,Gadget.eval_expand] at gap
  obtain ⟨x,y,he⟩ := tall_real 0 z
  change Heavy _ (tall 0 z) at heavy
  rw [he] at heavy
  exact card_of_heavy _ _ _ x y _ heavy _ gap

theorem no_undirected_bound (f : Pair → ℕ) (hf : Computable f) :
    ∃ w, Undirected w ∧ Demanding (f w) w := by
  obtain ⟨b,hb⟩ := unbounded_clock
  have g := hf.comp (pr_mirror.comp ((pr_tall 0).comp ((pr_query b).comp pr_two))).to_comp
  have twice := Primrec.nat_add.to_comp.comp g g
  obtain ⟨n,t,hs,ht,gt⟩ := hb _ (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp twice twice) (Primrec.const 2).to_comp)
  obtain ⟨h,⟨no,q,p,l,r,z,c⟩,_⟩ := mirror_tall b _ _ hs ht
  refine ⟨_,h,no,_,_,l,r,z,?_⟩
  intro D _ u e
  have up := below_floor t
  obtain ⟨hi,hj⟩ := c D u e
  omega

#print axioms costly_graph
#print axioms mirror_tall
#print axioms no_undirected_bound
end
end Bag.Effective.Flat
