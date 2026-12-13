import Bag.EffectiveSharpShape
import Bag.EffectiveSharpGoal
import Bag.EffectiveGridCode
import Bag.EffectiveWidthPlan
import Bag.EffectiveFiberRich

namespace Bag.Effective.Sharp
open Raw Corridor Flat Reg Reg.Control Form
open Mesh (Plan)
open scoped Classical
noncomputable section

abbrev source := Mesh.Grid.ar
abbrev basis := Mesh.Grid.schema
abbrev roll := Mesh.Grid.send
abbrev low := Mesh.Grid.LQ
abbrev high := Mesh.Grid.RQ
abbrev sizes := Mesh.Grid.fixedWidth

def bands (g : ℕ) := ports basis (fun r => ⟨Mesh.Grid.first r⟩) g

def Arrow (g k : ℕ) (w : Pair) :=
  ∃ q p : CQ binary, Flat.Real q p w ∧ Shape g q ∧ Shape g p ∧
    Width.Path q.body k ∧ Width.Path p.body k ∧ Width.TreeWidth p.body 2

variable (g : ℕ) (c : Block) (n : ℕ)
def arrow := draw (bands g) basis (roll c n)
def budget := sizes c + Width.footprint (branch (bands g))
def Q := Gadget.expand (branch (bands g)) (low c n)
def P := Gadget.expand (branch (bands g)) (high c n)

theorem pr_arrow : Primrec (arrow g c) := (pr_draw _ _).comp (Mesh.Grid.pr_send c)

theorem named : Flat.Real (Q g c n) (P g c n) (arrow g c n) := by
  obtain ⟨x,y,h⟩ := Mesh.Grid.send_code c n
  exact drawn (bands g) basis (low c n) (high c n) x y h

theorem sharp_L : Shape g (Q g c n) :=
  source_shape g (bands g) (Nat.lt_succ_self g) _ (Mesh.Grid.connected_LQ c n)
    ⟨.inl 0,.inl 1,fun h => (show (0 : Fin 3) ≠ 1 by decide) (Sum.inl.inj h)⟩

theorem sharp_R : Shape g (P g c n) :=
  source_shape g (bands g) (Nat.lt_succ_self g) _ (Mesh.Grid.connected_RQ c n)
    ⟨.inl 0,.inl 1,fun h => (show (0 : Fin 3) ≠ 1 by decide) (Sum.inl.inj h)⟩

theorem arrow_paths :
    Width.Path (Q g c n).body (budget g c) ∧ Width.Path (P g c n).body (budget g c) :=
  Mesh.Grid.path_binary (bands g) c n (Mesh.Grid.idx (Mesh.Grid.instanceOf c n))

theorem arrow_shape : Arrow g (budget g c) (arrow g c n) :=
  ⟨_,_,named g c n,sharp_L g c n,sharp_R g c n,(arrow_paths g c n).1,(arrow_paths g c n).2,
    Mesh.Grid.tree_rhs (bands g) (Mesh.Grid.instanceOf c n) _⟩

theorem arrow_law (u : Bool) :
    Included u (arrow g c n) ↔ ¬Stops (Reg.Control.code c n) (beginAt c n) := by
  have t := binary_transfer (bands g) (low c n) (high c n)
    (Mesh.Grid.safe_LQ c n) (Mesh.Grid.safe_RQ c n)
  have s := named g c n
  cases u
  · exact s.bag.trans (t.1.trans (Mesh.Grid.send_law c n))
  · exact s.set.trans (t.2.trans (Mesh.Grid.send_law c n))

theorem arrow_floor (t : ℕ) (h : Long c n t) {D : Type} [Fintype D]
    (d : Input binary D) (bad : (P g c n).eval d < (Q g c n).eval d) :
    floorSize t < Fintype.card D := by
  rw [Q,P,Gadget.eval_expand,Gadget.eval_expand] at bad
  exact Mesh.Grid.send_floor c n t h _ bad

theorem arrow_cost (t : ℕ) (e : Stops (Reg.Control.code c n) (beginAt c n))
    (runs : Long c n t) : Cost bin (floorSize t) (arrow g c n) := by
  have bad : ¬ (Q g c n).SetInput (P g c n) :=
    fun law => (arrow_law g c n true).mp ((named g c n).set.mpr law) e
  obtain ⟨x,y,h⟩ := named g c n
  rw [h]
  refine cost_of_heavy bin _ _ _ _ _ (sharp_L g c n).safe (sharp_R g c n).safe ?_
    (heavy_of_raw bin _ _ x y _ bad (fun _ _ d => arrow_floor g c n t runs d))
  intro r
  exact Fintype.card_bool.le.trans (by decide)

theorem arrow_series : Series (Arrow g) Included (Cost bin) :=
  fun b => ⟨budget g b, arrow g b,pr_arrow g b,
    fun i => ⟨arrow_shape g b i,arrow_law g b i,arrow_cost g b i⟩⟩

theorem directed : ∃ K, Conclusion (Arrow g) Included (Cost bin) K :=
  from_series _ _ _ (arrow_series g) counter_RE

#print axioms arrow_law
#print axioms arrow_shape
#print axioms arrow_floor
#print axioms arrow_series
#print axioms directed
end
end Bag.Effective.Sharp
