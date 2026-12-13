import Bag.EffectiveSharpArrow
import Bag.EffectiveTriple

namespace Bag.Effective.Sharp
open Raw Flat Reg Reg.Control Form
noncomputable section

def Tri (k : ℕ) (w : Pair) := ∃ q p : CQ Triple.ternary,
  RealTernary q p w ∧ TernaryShape k q ∧ TernaryShape k p ∧ Width.Acyclic p.body 554

variable (c : Block) (n : ℕ)
def tri := triple Mesh.Grid.layout basis (roll c n)
def triWidth := max (sizes c + 208) 554

theorem pr_tri : Primrec (tri c) :=
  (pr_triple Mesh.Grid.layout basis).comp (Mesh.Grid.pr_send c)

theorem tri_shape : Tri (triWidth c) (tri c n) := by
  obtain ⟨x,y,e⟩ := Mesh.Grid.send_code c n
  obtain ⟨u,v,h⟩ := triple_correct Mesh.Grid.layout basis (low c n) (high c n) x y e
  obtain ⟨l,r⟩ := Mesh.Grid.path_plan c n (Mesh.Grid.idx (Mesh.Grid.instanceOf c n))
  exact ⟨_,_,⟨u,v,h⟩,
    ternary_side Mesh.Grid.layout (low c n) (Mesh.Grid.safe_LQ c n)
      (Mesh.Grid.connected_LQ c n) (Mesh.Grid.regular_LQ c n) l,
    ternary_side Mesh.Grid.layout (high c n) (Mesh.Grid.safe_RQ c n)
      (Mesh.Grid.connected_RQ c n) (Mesh.Grid.regular_RQ c n) r,
    Triple.acyclic Mesh.Grid.layout (high c n) 4 (Mesh.Grid.regular_RQ c n)
      (Mesh.Grid.join_RQ c n)⟩

theorem tri_law (u : Bool) :
    Included u (tri c n) ↔ ¬Stops (Reg.Control.code c n) (beginAt c n) := by
  obtain ⟨x,y,h⟩ := Mesh.Grid.send_code c n
  exact (triple_semantics Mesh.Grid.layout basis (low c n) (high c n) x y h
    (Mesh.Grid.safe_LQ c n) (Mesh.Grid.safe_RQ c n) u).trans (Mesh.Grid.send_law c n)

theorem tri_cost (t : ℕ) (e : Stops (Reg.Control.code c n) (beginAt c n))
    (runs : Long c n t) : Cost ter (floorSize t) (tri c n) := by
  obtain ⟨x,y,h⟩ := Mesh.Grid.send_code c n
  have big : Heavy (floorSize t) (tri c n) := triple_heavy Mesh.Grid.layout basis
    (low c n) (high c n) x y h (Mesh.Grid.safe_LQ c n) (Mesh.Grid.safe_RQ c n) _
    (fun law => (Mesh.Grid.send_law c n).mp law e)
    (fun _ _ d => Mesh.Grid.send_floor c n t runs d)
  obtain ⟨q,p,⟨i,j,eq⟩,a,b,_⟩ := tri_shape c n
  rw [eq] at big ⊢
  exact cost_of_heavy ter q p i j _ a.1 b.1 (fun _ => (Fintype.card_fin 3).le) big

theorem tri_series : Series Tri Included (Cost ter) :=
  fun b => ⟨triWidth b,tri b,pr_tri b,
    fun i => ⟨tri_shape b i,tri_law b i,tri_cost b i⟩⟩

theorem ternary : ∃ K, Conclusion Tri Included (Cost ter) K :=
  from_series _ _ _ tri_series counter_RE

#print axioms tri_shape
#print axioms tri_law
#print axioms tri_series
#print axioms ternary
end
end Bag.Effective.Sharp
