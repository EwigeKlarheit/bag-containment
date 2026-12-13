import Bag.EffectiveShape
/- A rigid indicator with two nonadjacent ports 0,3. All its vertices
   belong to an edge-connected chain of triangles; no high-girth
   hypothesis is needed on an input to the indicator substitution. -/
namespace Bag.Effective.J
noncomputable section

abbrev V := Fin 9
def links : List (V × V) := [(0,1),(0,2),(1,2),(1,3),(2,3),(1,4),(3,4),(1,5),(4,5),(1,6),(5,6),(5,7),(6,7),(6,8),(7,8),(0,8)]
def nb : V → List V
  | 0 => [1,2,8]
  | 1 => [0,2,3,4,5,6]
  | 2 => [0,1,3]
  | 3 => [1,2,4]
  | 4 => [1,3,5]
  | 5 => [1,4,6,7]
  | 6 => [1,5,7,8]
  | 7 => [5,6,8]
  | 8 => [0,6,7]

def adj (i j : V) := j ∈ nb i
instance (i j : V) : Decidable (adj i j) := inferInstanceAs (Decidable (j ∈ nb i))

theorem edges : ∀ i j, adj i j ↔ (i,j) ∈ links ∨ (j,i) ∈ links := by decide +kernel

theorem sym {i j : V} (h : adj i j) : adj j i :=
  (edges j i).mpr ((edges i j).mp h).symm

theorem loop : ∀ i, ¬adj i i := by decide +kernel

def paint : V → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 0
  | 4 => 2
  | 5 => 0
  | 6 => 2
  | 7 => 1
  | 8 => 3

theorem four : ∀ i j, adj i j → paint i ≠ paint j := by decide +kernel

def common (x y : V) := (nb x).filter (fun z => decide (adj y z))

theorem in_common {x y z : V} (a : adj x z) (b : adj y z) : z ∈ common x y :=
  List.mem_filter.mpr ⟨a,decide_eq_true b⟩

def test (a : V) : Bool :=
  (nb a).all fun b =>
  (common a b).all fun c =>
  (common b c).all fun d =>
  (common b d).all fun e =>
  (common b e).all fun f =>
  (common b f).all fun g =>
  (common f g).all fun h =>
  (common g h).all fun i =>
  decide (adj a i → a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 ∧ e = 4 ∧
    f = 5 ∧ g = 6 ∧ h = 7 ∧ i = 8)

set_option maxHeartbeats 1000000 in
theorem rigid_check : ∀ a, test a = true := by decide +kernel

theorem rigid (f : V → V) (h : ∀ i j, adj i j → adj (f i) (f j)) : ∀ i, f i = i := by
  have t := rigid_check (f 0)
  simp only [test,List.all_eq_true,decide_eq_true_eq] at t
  obtain ⟨a,b,c,d,e,g,k,m,n⟩ := t _ (h 0 1 (by decide))
    _ (in_common (h 0 2 (by decide)) (h 1 2 (by decide)))
    _ (in_common (h 1 3 (by decide)) (h 2 3 (by decide)))
    _ (in_common (h 1 4 (by decide)) (h 3 4 (by decide)))
    _ (in_common (h 1 5 (by decide)) (h 4 5 (by decide)))
    _ (in_common (h 1 6 (by decide)) (h 5 6 (by decide)))
    _ (in_common (h 5 7 (by decide)) (h 6 7 (by decide)))
    _ (in_common (h 6 8 (by decide)) (h 7 8 (by decide))) (h 0 8 (by decide))
  intro i
  fin_cases i <;> assumption

theorem no_three (c : V → Fin 3) (h : ∀ i j, adj i j → c i ≠ c j) : False := by
  let u (i : Fin 3) : V := ⟨i.val,by omega⟩
  have yes : ∀ i j, i ≠ j → adj (u i) (u j) := by
    unfold u
    decide +kernel
  have e := rigid (u ∘ c) (fun i j a => yes _ _ (h i j a)) 3
  have eq : (c 3).val = 3 := congrArg Fin.val e
  omega

theorem pigment {A : Type} (x : V → A) (h : ∀ i j, adj i j → x i = x j) :
    ∀ i, x i = x 0 := by
  have h1 := (h 0 1 (by decide)).symm
  have h2 := (h 0 2 (by decide)).symm
  have h3 := (h 1 3 (by decide)).symm.trans h1
  have h4 := (h 1 4 (by decide)).symm.trans h1
  have h5 := (h 1 5 (by decide)).symm.trans h1
  have h6 := (h 1 6 (by decide)).symm.trans h1
  have h7 := (h 5 7 (by decide)).symm.trans h5
  have h8 := (h 0 8 (by decide)).symm
  intro i
  fin_cases i <;> first | rfl | assumption

#print axioms no_three
#print axioms rigid_check
#print axioms rigid
#print axioms four
end
end Bag.Effective.J
