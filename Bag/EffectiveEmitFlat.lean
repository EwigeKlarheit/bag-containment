import Bag.EffectiveColumns

namespace Bag.Effective.Flat
open Raw Encodable
noncomputable section

variable (d : Index)

def leaf (l : Support) : Atom ℕ := (encode (chosen d l) + 1,chosen d l)
def symbol (a : Option Support) : Atom ℕ :=
  Option.casesOn a (0,cells d) (leaf d)
def block (r : Row) : Closed := (cells d,r.map (symbol d))

def arm (l : Support) : Piece :=
  (rest d l,[(0,(cells d).map fun i => if i ∈ coords d l then .inl i else .inr i)])

def prize (l : Support) : Piece :=
  fresh (chosen d l,[leaf d l])

def leftCode (L : Rows) : Code :=
  close [] ((L.map (fresh ∘ block d)).foldr join blank)

def rightCode (L : Rows) (A B : Terms) : Code :=
  close (cells d)
    (join (join ((L.map (fixed ∘ block d)).foldr join blank)
      ((A.map (arm d)).foldr join blank)) ((B.map (prize d)).foldr join blank))

def flatten (z : Syntax) : Pair :=
  (0,leftCode z.1 z.2.1,rightCode z.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)

theorem stamp_atom (i : Option Support) :
    symbol d i = stamp (signature d) (grid d).tag (Effective.atom d i) := by
  cases i with
  | none => simp only [symbol,← grid_names]; rfl
  | some l => simp only [symbol,leaf,chosen_eq]; rfl

theorem block_eq (r : Row) :
    block d r = render (signature d) (Effective.row d r) (grid d) := by
  rw [block,render,← grid_names]
  change (_,_) = (_,List.map _ (r.map _))
  rw [List.map_map]
  exact congrArg (Prod.mk _) (congrArg (fun f => List.map f r) (funext (stamp_atom d)))

theorem arm_eq (l : Support) :
    prints (signature d) (grid d) (singleA (support d l)) (arm d l) := by
  refine ⟨outside d (support d l),?_⟩
  rw [arm,rest_eq,← grid_names]
  let s := support d l
  change (_,[(0,((grid d).seq.map (grid d).tag).map _)]) =
    (_,[(0,(grid d).seq.map (Sum.map (grid d).tag (outside d s).tag ∘ wire s))])
  rw [List.map_map]
  congr 3
  apply List.map_congr_left
  intro i _
  dsimp only [s]
  by_cases h : i ∈ support d l
  · simp only [Function.comp_apply,entry,wire,if_pos h,dif_pos h]
    rfl
  · simp only [Function.comp_apply,entry,wire,if_neg h,dif_neg h]
    rfl

theorem prize_eq (l : Support) :
    prints (signature d) (grid d) (Open.fresh (Col d) (singleB (support d l))) (prize d l) := by
  have r : (chosen d l,[leaf d l]) =
      render (signature d) (singleB (support d l)) (within d (support d l)) := by
    rw [leaf,chosen_eq]; rfl
  rw [prize,r]
  exact prints.fresh _ _

theorem left_rep (L : Rows) :
    ∃ v : Names (leftRows d L).V, leftCode d L = code (signature d) (leftRows d L) v := by
  apply prints.close (u:=zero)
  apply prints.each
  intro i
  simp only [Function.comp_apply,block_eq]
  exact prints.fresh _ _

theorem right_rep (L : Rows) (A B : Terms) :
    ∃ v : Names (rightRows d L A B).V,
      rightCode d L A B = code (signature d) (rightRows d L A B) v := by
  rw [rightCode,← grid_names]
  apply prints.close
  apply prints.join
  · apply prints.join
    · apply prints.each
      intro i
      simp only [Function.comp_apply,block_eq]
      exact prints.fixed _ _
    · have eq : Open.each singleA (A.map (support d)) =
          Open.each (fun l => singleA (support d l)) A := by
        induction A with
        | nil => rfl
        | cons i A ih => rw [List.map_cons,Open.each,Open.each,ih]
      rw [eq]
      exact prints.each _ _ _ (arm_eq d)
  · have eq : Open.each (fun S => Open.fresh (Col d) (singleB S)) (B.map (support d)) =
          Open.each (fun l => Open.fresh (Col d) (singleB (support d l))) B := by
      induction B with
      | nil => rfl
      | cons i B ih => rw [List.map_cons,Open.each,Open.each,ih]
    rw [eq]
    exact prints.each _ _ _ (prize_eq d)

theorem flatten_eq (z : Syntax) :
    ∃ (x : Names (lhs z).V) (y : Names (rhs z).V), flatten z =
      (0,code (signature z.1) (lhs z) x,code (signature z.1) (rhs z) y) := by
  obtain ⟨x,h⟩ := left_rep z.1 z.2.1
  obtain ⟨y,k⟩ := right_rep z.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  exact ⟨x,y,by rw [flatten,h,k]; rfl⟩

theorem flatten_bag (z : Syntax) : Included false (flatten z) ↔ bagBag z := by
  obtain ⟨x,y,h⟩ := flatten_eq z
  rw [h]
  exact included_bag _ _ _ _ _

theorem flatten_set (z : Syntax) : Included true (flatten z) ↔ bagSet z := by
  obtain ⟨x,y,h⟩ := flatten_eq z
  rw [h]
  exact included_set _ _ _ _ _

#print axioms flatten_bag
#print axioms flatten_set
end
end Bag.Effective.Flat
