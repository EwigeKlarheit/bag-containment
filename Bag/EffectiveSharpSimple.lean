import Bag.EffectiveSharpArrow

namespace Bag.Effective.Sharp
open Raw Corridor Flat Reg Reg.Control Form J
noncomputable section

def Simple (k : ℕ) (w : Pair) :=
  ∃ (q p : CQ binary) (l : Bright q) (r : Bright p), Flat.Real q p w ∧
    (frame q l).PathWidth k ∧ (frame p r).PathWidth k ∧
    (Compared w ↔ ∀ (D : Type) [Fintype D] (g : Graph D),
      homs (frame q l) g ≤ homs (frame p r) g)

def Price (n : ℕ) (w : Pair) :=
  ¬Compared w ∧ ∃ (q p : CQ binary) (l : Bright q) (r : Bright p), Flat.Real q p w ∧
    ∀ (D : Type) [Fintype D] (g : Graph D),
      homs (frame p r) g < homs (frame q l) g →
        n < Fintype.card D ∧ n < 4 * edgeCount g + 2

variable (c : Block) (n : ℕ)

def simple := mirror (arrow 0 c n)

theorem pr_simple : Primrec (simple c) := pr_mirror.comp (pr_arrow 0 c)

theorem simple_shape : Simple (budget 0 c + 7) (simple c n) := by
  obtain ⟨l,r⟩ := arrow_paths 0 c n
  have a := sharp_L 0 c n
  have b := sharp_R 0 c n
  have eq := (named 0 c n).mirror
  exact ⟨_,_,bright _ a,bright _ b,eq,path_bright _ a _ l,path_bright _ b _ r,
    hom_pair _ _ eq⟩

theorem simple_law : Compared (simple c n) ↔ ¬Stops (Reg.Control.code c n) (beginAt c n) :=
  (named 0 c n).mirror.compared.trans ((J.transfer (bands 0) (low c n) (high c n)
    (Mesh.Grid.safe_LQ c n) (Mesh.Grid.safe_RQ c n) (sharp_L 0 c n).safe (sharp_R 0 c n).safe).trans
      (Mesh.Grid.send_law c n))

theorem simple_floor (t : ℕ) (h : Long c n t)
    {D : Type} [Fintype D] (d : Input binary D)
    (e : (decorate (P 0 c n)).eval d < (decorate (Q 0 c n)).eval d) :
    floorSize t < Fintype.card D := by
  rw [decorate,decorate,Gadget.eval_expand,Gadget.eval_expand] at e
  exact arrow_floor 0 c n t h _ e

theorem simple_cost (t : ℕ) (e : Stops (Reg.Control.code c n) (beginAt c n))
    (runs : Long c n t) : Price (floorSize t) (simple c n) := by
  have l := bright _ (sharp_L 0 c n)
  have r := bright _ (sharp_R 0 c n)
  refine ⟨fun u => (simple_law c n).mp u e,_,_,l,r,(named 0 c n).mirror,?_⟩
  intro D _ g gap
  rw [hom_count,hom_count] at gap
  have sz := simple_floor c n t runs _ gap
  rw [← Gadget.exact_count _ r.safe (Flat.supports (table g)),
      ← Gadget.exact_count _ l.safe (Flat.supports (table g))] at gap
  have act := simple_floor c n t runs _ gap
  have count := active_le (table g) 2 (fun _ => Fintype.card_bool.le)
  unfold edgeCount
  omega

theorem simple_series : Series Simple (fun _ => Compared) Price :=
  fun b => ⟨budget 0 b + 7, simple b,pr_simple b,
    fun i => ⟨simple_shape b i,fun _ => simple_law b i,simple_cost b i⟩⟩

theorem undirected : ∃ K, Conclusion Simple (fun _ => Compared) Price K :=
  from_series _ _ _ simple_series (fun _ => compared_RE)

#print axioms simple_law
#print axioms simple_shape
#print axioms simple_floor
#print axioms simple_series
#print axioms undirected
end
end Bag.Effective.Sharp
