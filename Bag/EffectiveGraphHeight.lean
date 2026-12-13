import Bag.EffectiveMarkCode
import Bag.EffectiveShape

/- Quantitative direction on the same serialized one-symbol binary
   language. A strict graph comparison yields a strict marked comparison
   on the very same domain by interpreting and slicing. -/
namespace Bag.Effective.Flat
open Raw Raw.Corridor Reg Reg.Control Form
noncomputable section

def Heavy (n : ℕ) (w : Pair) : Prop :=
  ¬ Included true w ∧
  ∀ (s : Bool) (u : Trial), count s w.1 w.2.2 u < count s w.1 w.2.1 u → n < u.1

theorem heavy_of_raw {R : Type} {a : R → Type} [Fintype R] [∀ r, Fintype (a r)]
    (s : Schema a) (q p : CQ a) (x : Names q.V) (y : Names p.V) (n : ℕ)
    (bad : ¬ q.SetInput p)
    (bound : ∀ (D : Type) [Fintype D] (d : Input a D), p.eval d < q.eval d → n < Fintype.card D) :
    Heavy n (0,code s q x,code s p y) := by
  refine ⟨fun e => bad ((included_set _ _ _ _ _).mp e),?_⟩
  rintro t ⟨d,w,z⟩ e
  change count t 0 (code s p y) (d,w,z) < count t 0 (code s q x) (d,w,z) at e
  by_cases h : w = []
  · subst w
    rw [count_code s _ p y (Equiv.refl (Fin d)),count_code s _ q x (Equiv.refl (Fin d))] at e
    simpa only [Fintype.card_fin] using bound (Fin d) _ e
  · rw [empty_count s t p y (d,w,z) h,empty_count s t q x (d,w,z) h] at e
    exact (lt_irrefl _ e).elim

def tall (g : ℕ) (z : Syntax) : Pair := canvases (g+1) (markTable z.1) (markPair z)
def wide (g : ℕ) (d : Index) := picture (markSchema d) (markTable d) (mark_cover d) (g+1)

theorem pr_tall (g : ℕ) : Primrec (tall g) :=
  (pr_canvases _).comp (pr_markTable.comp Primrec.fst) pr_markPair

theorem tall_real (g : ℕ) (z : Syntax) :
    Real (wide g z.1 (markLeft z)) (wide g z.1 (markRight z)) (tall g z) := by
  obtain ⟨x,y,h⟩ := markPair_eq z
  obtain ⟨i,hi⟩ := panel_eq _ _ (mark_cover z.1) (g+1) _ x
  obtain ⟨j,hj⟩ := panel_eq _ _ (mark_cover z.1) (g+1) _ y
  exact ⟨i,j,by rw [tall,h,canvases]; dsimp only; rw [hi,hj]; rfl⟩

theorem not_empty {R : Type} {a : R → Type} (q : CQ a) (h : q.Safe) (v : q.V) :
    q.body ≠ [] := by
  obtain ⟨u,hu,_⟩ := h v
  intro e; rw [e] at hu; cases hu

theorem tall_bound (g : ℕ) (b : Block) (n t : ℕ) (e : Stops (Reg.Control.code b n) (beginAt b n))
    (runs : Long b n t) :
    DirectedPair g (tall g (query b n)) ∧ Heavy (floorSize t) (tall g (query b n)) := by
  let z := query b n
  have h := mark_standard b n
  have l := not_empty (markLeft z) h.1.1 (.inl false)
  have r := not_empty (markRight z) h.2.1 (.inl false)
  have real := tall_real g z
  refine ⟨⟨_,_,real,shape _ _ (Nat.lt_succ_self g) _ h.1.1 h.1.2.1 l,
    shape _ _ (Nat.lt_succ_self g) _ h.2.1 h.2.2.1 r⟩,?_⟩
  have f := picture_transfer _ _ (mark_cover z.1) (g+1) _ _ h.1.1 h.2.1 l r h.1.2.1
  have bad := mark_counterexample b n e
  obtain ⟨x,y,u⟩ := real
  change Heavy _ (tall g z)
  rw [u]
  refine heavy_of_raw _ _ _ _ _ _ (fun a => bad (fun D _ d _ => (f.2.mp a) D d)) ?_
  intro D _ d gap
  unfold wide picture at gap
  rw [Gadget.eval_expand,Gadget.eval_expand] at gap
  obtain ⟨c,gt⟩ := Hub.lower _ _ _ gap
  exact marked_lower b n t runs _ gt

theorem no_binary_bound (g : ℕ) (f : Pair → ℕ) (hf : Computable f) :
    ∃ w, DirectedPair g w ∧ Heavy (f w) w := by
  obtain ⟨b,hb⟩ := unbounded_clock
  obtain ⟨n,t,hs,ht,gt⟩ := hb _
    (hf.comp ((pr_tall g).comp ((pr_query b).comp pr_two)).to_comp)
  obtain ⟨c,no,h⟩ := tall_bound g b _ _ hs ht
  exact ⟨_,c,no,fun s u e => (gt.trans_le (below_floor t)).trans (h s u e)⟩

#print axioms heavy_of_raw
#print axioms pr_tall
#print axioms tall_bound
#print axioms no_binary_bound
end
end Bag.Effective.Flat
