import Bag.Raw

/- The common vocabulary. A is the full relation and B_S is indexed by a
   support. All unused symbols can be assigned arbitrary multiplicities. -/
namespace Bag.Raw
open Form Finset
open scoped Classical
noncomputable section
variable {I D : Type}

abbrev R (I : Type) := Option (Finset I)

def ar : R I → Type
  | none => I
  | some S => ↥S

instance [Fintype I] (r : R I) : Fintype (ar r) := by
  cases r with
  | none => exact inferInstanceAs (Fintype I)
  | some S => exact inferInstanceAs (Fintype ↥S)

def feed (d : DB I D) : Input (ar (I:=I)) D
  | none => d.A
  | some S => d.B S

def decode (d : Input (ar (I:=I)) D) : DB I D :=
  ⟨d none,fun S => d (some S)⟩

theorem feed_decode (d : Input (ar (I:=I)) D) : feed (decode d) = d := by
  funext r; cases r <;> rfl

theorem feed_set (d : DB I D) : IsSet (feed d) ↔ d.IsSet := by
  refine ⟨fun h => ⟨h none,fun S => h (some S)⟩,?_⟩
  rintro ⟨a,b⟩ (_|S)
  · exact a
  · exact b S

def full : Atom (ar (I:=I)) I := ⟨none,id⟩
def part (S : Finset I) : Atom (ar (I:=I)) I := ⟨some S, Subtype.val⟩
def center (F : Form I) : Body (ar (I:=I)) I := full :: F.pos.map part

theorem center_weight (F : Form I) (d : DB I D) (x : I → D) :
    Body.wt (center F) (feed d) x = F.weight d x := by
  rw [Body.wt,center,List.map_cons,List.prod_cons,List.map_map]
  rfl

def singleB (S : Finset I) : CQ (ar (I:=I)) where
  V := ↥S
  body := [⟨some S,id⟩]

theorem eval_singleB [Fintype D] (d : DB I D) (S : Finset I) :
    (singleB S).eval (feed d) = d.size S := by
  let e : ((singleB S).V → D) ≃ (↥S → D) := Equiv.refl _
  refine Fintype.sum_equiv e (Body.wt (singleB S).body (feed d)) (d.B S) (fun y => ?_)
  exact mul_one _

/-- Fresh variables for exactly the positions not shared with the center. -/
abbrev Others (S : Finset I) := {i : I // i ∉ S}

def wire (S : Finset I) (i : I) : I ⊕ Others S :=
  if h : i ∈ S then Sum.inl i else Sum.inr ⟨i,h⟩

def stitch (S : Finset I) (x : I → D) (y : Others S → D) : I → D :=
  Sum.elim x y ∘ wire S

theorem stitch_left (S : Finset I) (x : I → D) (y : Others S → D) :
    Form.restrict S (stitch S x y) = Form.restrict S x := by
  funext i
  simp [Form.restrict,stitch,wire,i.property]

theorem stitch_right (S : Finset I) (x : I → D) (y : Others S → D) (i : Others S) :
    stitch S x y i.val = y i := by
  simp [stitch,wire,i.property]

variable [Fintype I] [Fintype D]

def singleA (S : Finset I) : Open (ar (I:=I)) I where
  Y := Others S
  body := [⟨none,wire S⟩]

theorem sum_stitch (S : Finset I) (x : I → D) (f : (I → D) → ℕ) :
    (∑ y : Others S → D, f (stitch S x y)) =
      ∑ z : I → D, if Form.restrict S z = Form.restrict S x then f z else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun y _ => stitch S x y)
    (fun y _ => mem_filter.mpr ⟨mem_univ _,stitch_left S x y⟩) ?_ ?_ (fun _ _ => rfl)
  · intro y₁ _ y₂ _ e
    funext i
    rw [← stitch_right S x y₁ i,← stitch_right S x y₂ i]
    exact congrFun e i.val
  · intro z hz
    refine ⟨fun i => z i.val,mem_univ _,?_⟩
    funext i
    by_cases hi : i ∈ S
    · have e := congrFun (mem_filter.mp hz).2 (⟨i,hi⟩ : ↥S)
      simpa [stitch,wire,hi,Form.restrict] using e.symm
    · exact stitch_right S x (fun j => z j.val) ⟨i,hi⟩

theorem eval_singleA (d : DB I D) (S : Finset I) (x : I → D) :
    (singleA S).eval (feed d) x = d.degree S x := by
  rw [DB.degree,← sum_stitch]
  let e : ((singleA S).Y → D) ≃ (Others S → D) := Equiv.refl _
  refine Fintype.sum_equiv e (fun y => Body.wt (singleA S).body (feed d) (Sum.elim x y))
    (fun y => d.A (stitch S x y)) (fun y => ?_)
  exact mul_one _

def base (F : Form I) : CQ (ar (I:=I)) where
  V := I
  body := center F

theorem eval_base (F : Form I) (d : DB I D) :
    (base F).eval (feed d) = ∑ x, F.weight d x := by
  let e : ((base F).V → D) ≃ (I → D) := Equiv.refl _
  exact Fintype.sum_equiv e (Body.wt (base F).body (feed d)) (F.weight d) (center_weight F d)

#print axioms eval_singleA
#print axioms eval_singleB
#print axioms eval_base
end
end Bag.Raw
