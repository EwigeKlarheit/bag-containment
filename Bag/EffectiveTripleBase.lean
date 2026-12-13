import Bag.EffectiveSubstitute

/- Equal-length paths in the second and third columns. Four rows encode
   one bit by identifying exactly one of the two adjacent pairs of labels.
   The first column uses the range of the identification map, so there are
   no vacuous variables in the resulting query. -/
namespace Bag.Raw.Triple
open scoped Classical
noncomputable section
variable {R D V J : Type} {a : R → Type} {b : ℕ}

abbrev ternary : Unit → Type := fun _ => Fin 3
abbrev Role (R : Type) := Option (R × Bool)
abbrev Word (b : ℕ) := Fin b → Bool

structure Layout {R : Type} (a : R → Type) where
  x : ∀ r, a r
  y : ∀ r, a r
  z : ∀ r, a r
  xy : ∀ r, x r ≠ y r
  yz : ∀ r, y r ≠ z r
  cover : ∀ r i, i = x r ∨ i = y r ∨ i = z r
  b : ℕ
  pos : 0 < b
  code : Role R ↪ Word b

theorem codes [Fintype R] (b : ℕ) (h : 1 + Fintype.card R * 2 ≤ 2 ^ b) :
    Nonempty (Role R ↪ Word b) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa [Role,Word,Fintype.card_fun,Nat.add_comm] using h

def vec (u v w : V) : Fin 3 → V
  | 0 => u
  | 1 => v
  | 2 => w

theorem map_vec {W : Type} (f : V → W) (u v w : V) :
    f ∘ vec u v w = vec (f u) (f v) (f w) := by
  funext i; fin_cases i <;> rfl

def row (u v w : V) : Atom ternary V := ⟨(),vec u v w⟩

def one (u v w : V) : Open ternary V where
  Y := Empty
  body := [row (.inl u) (.inl v) (.inl w)]

def hide [Fintype J] (q : Open ternary (V ⊕ J)) : Open ternary V where
  Y := J ⊕ q.Y
  body := q.body.map (Atom.rename (Equiv.sumAssoc V J q.Y))

theorem eval_one [Fintype D] (d : Input ternary D) (x : V → D) (u v w : V) :
    (one u v w).eval d x = d () (vec (x u) (x v) (x w)) := by
  letI : IsEmpty (one u v w).Y := inferInstanceAs (IsEmpty Empty)
  rw [Open.eval,Fintype.sum_unique]
  simp [one,Body.wt,row,map_vec]

theorem eval_hide [Fintype D] [Fintype J] {T : Type} [Fintype T] (d : Input ternary D)
    (x : V → D) (q : Open ternary (V ⊕ J)) (e : (J → D) ≃ T) :
    (hide q).eval d x = ∑ y : T, q.eval d (Sum.elim x (e.symm y)) := by
  let g := fun z : T × (q.Y → D) =>
    Body.wt q.body d (Sum.elim (Sum.elim x (e.symm z.1)) z.2)
  rw [show (∑ y : T, q.eval d (Sum.elim x (e.symm y))) = ∑ z, g z from
    (Fintype.sum_prod_type g).symm]
  let r : ((hide q).Y → D) ≃ T × (q.Y → D) :=
    (Equiv.sumArrowEquivProdArrow J q.Y D).trans
      (Equiv.prodCongr e (Equiv.refl _))
  refine Fintype.sum_equiv r _ g fun y => ?_
  simp only [hide,Body.wt_rename,g]
  change _ = Body.wt q.body d (Sum.elim (Sum.elim x (e.symm (e (y ∘ Sum.inl)))) (y ∘ Sum.inr))
  rw [Equiv.symm_apply_apply]
  congr 1
  funext v; rcases v with (_|_)|_ <;> rfl

theorem eval_hide_unit [Fintype D] (d : Input ternary D) (x : V → D)
    (q : Open ternary (V ⊕ Unit)) :
    (hide q).eval d x = ∑ y : D, q.eval d (Sum.elim x fun _ => y) :=
  eval_hide d x q (Equiv.funUnique _ _)

def ends (x y : D) (s : Bool) : D := if s then y else x

def sides (D : Type) : (Bool → D) ≃ D × D where
  toFun f := (f false,f true)
  invFun p := ends p.1 p.2
  left_inv f := by funext i; cases i <;> rfl
  right_inv _ := rfl

theorem eval_hide_bool [Fintype D] (d : Input ternary D) (x : V → D)
    (q : Open ternary (V ⊕ Bool)) :
    (hide q).eval d x = ∑ u : D, ∑ v : D, q.eval d (Sum.elim x (ends u v)) := by
  rw [eval_hide d x q (sides D),Fintype.sum_prod_type]; rfl

def shade (w : Word b) (i : Fin (4 * b)) : Fin (4 * b) :=
  if w ⟨i.val / 4, by omega⟩ = decide (2 ≤ i.val % 4)
  then ⟨2 * (i.val / 2), by omega⟩ else i

theorem read_bit (w : Word b) (i : Fin b) (c : Bool) :
    shade w ⟨4 * i.val + 2 * c.toNat,by cases c <;> simp <;> omega⟩ =
    shade w ⟨4 * i.val + 2 * c.toNat + 1,by cases c <;> simp <;> omega⟩ ↔ w i = c := by
  let j := 2 * c.toNat
  have hj : j ≤ 2 := by unfold j; cases c <;> decide
  have e : (⟨(4 * i.val + j) / 4, by omega⟩ : Fin b) = i := Fin.ext (by simp; omega)
  have e' : (⟨(4 * i.val + j + 1) / 4, by omega⟩ : Fin b) = i := Fin.ext (by simp; omega)
  have d : decide (2 ≤ (4 * i.val + j) % 4) = c := by
    unfold j; cases c <;> simp
  have d' : decide (2 ≤ (4 * i.val + j + 1) % 4) = c := by
    unfold j; cases c <;> simp <;> omega
  unfold shade
  rw [e,e',d,d']
  split_ifs <;> simp_all only [Fin.mk.injEq]
  · simp only [iff_true]; omega
  · simp

theorem read_word {w v : Word b}
    (h : ∀ i j, shade w i = shade w j → shade v i = shade v j) : w = v := by
  funext i
  exact ((read_bit v i (w i)).mp (h _ _ ((read_bit w i _).mpr rfl))).symm

abbrev Mark (w : Word b) := Set.range (shade w)
abbrev Aux (w : Word b) := Fin (4*b) ⊕ Mark w

def start (w : Word b) (u : V) (i : Fin (4*b)) : V ⊕ Aux w :=
  if h : i.val = 0 then .inl u else .inr (.inl ⟨i.val - 1,by omega⟩)

def line (w : Word b) (u : V) (i : Fin (4*b)) : Atom ternary (V ⊕ Aux w) :=
  row (.inr (.inr (Set.rangeFactorization (shade w) i))) (start w u i) (.inr (.inl i))

def tag (w : Word b) (u : V) : Open ternary V where
  Y := Aux w
  body := List.ofFn (line w u)

def value (w : Word b) (x : V) : Open ternary V :=
  hide (Open.join (hide (one (.inr ()) (.inl (.inl x)) (.inl (.inr ()))))
    (tag w (.inr ())))

def pair (l : Word b) (x y : V) : Open ternary V :=
  hide (Open.join (one (.inl x) (.inl y) (.inr ())) (tag l (.inr ())))

def chain (l r : Word b) (x y z : V) : Open ternary V :=
  hide (Open.join
    (Open.join (one (.inl x) (.inl y) (.inr false)) (tag l (.inr false)))
    (Open.join (one (.inr false) (.inl y) (.inr true))
      (Open.join (one (.inl z) (.inl y) (.inr true)) (tag r (.inr true)))))

def branch (m : Layout a) : Gadget.Family a ternary := fun t =>
  let x := m.x t
  let y := m.y t
  let z := m.z t
  let v := m.code none
  let l := m.code (some (t,false))
  let r := m.code (some (t,true))
  Open.join (Open.join (value v x) (value v y))
    (if x = z then pair l x y else Open.join (value v z) (chain l r x y z))

#print axioms read_word
#print axioms eval_hide
end
end Bag.Raw.Triple
