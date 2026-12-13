import Bag.RawStar

/- Syntactic checks on the raw list of atom occurrences. The constructions
   use every variable. Nullary atoms are unnecessary for nonempty column
   alphabets once empty positive supports have been removed. -/
namespace Bag.Raw
open Form Finset
open scoped Classical
noncomputable section

namespace Open
variable {R P : Type} {ar : R → Type} {q p : Open ar P}

def Safe (q : Open ar P) := ∀ y : q.Y, Body.Uses q.body (Sum.inr y)
def Total (q : Open ar P) := ∀ x : P, Body.Uses q.body (Sum.inl x)
def Positive (q : Open ar P) := Body.Positive q.body

theorem Safe.close [Fintype P] (h : q.Safe) (t : q.Total) : q.close.Safe := by
  intro v
  change P ⊕ q.Y at v
  cases v with
  | inl x => exact t x
  | inr y => exact h y

theorem Total.join (t : q.Total) (p : Open ar P) : (q.join p).Total := by
  intro x
  exact ((t x).rename (Sum.map id (@Sum.inl q.Y p.Y))).left _

theorem Safe.join (h : q.Safe) (k : p.Safe) : (q.join p).Safe := by
  intro v
  change q.Y ⊕ p.Y at v
  cases v with
  | inl y => exact ((h y).rename (Sum.map id (@Sum.inl q.Y p.Y))).left _
  | inr y => exact ((k y).rename (Sum.map id (@Sum.inr q.Y p.Y))).right _

theorem Positive.join (h : q.Positive) (k : p.Positive) : (q.join p).Positive :=
  (Body.Positive.rename h (Sum.map id (@Sum.inl q.Y p.Y))).append
    (Body.Positive.rename k (Sum.map id (@Sum.inr q.Y p.Y)))

theorem safe_unit : (unit ar P).Safe := fun v => Empty.elim v

theorem positive_unit : (unit ar P).Positive :=
  fun _ h => False.elim (List.not_mem_nil h)

theorem Safe.power (h : q.Safe) (n : ℕ) : (q.power n).Safe := by
  induction n with
  | zero => exact safe_unit
  | succ n ih => exact h.join ih

theorem Positive.power (h : q.Positive) (n : ℕ) : (q.power n).Positive := by
  induction n with
  | zero => exact positive_unit
  | succ n ih => exact h.join ih

theorem Total.power (h : q.Total) (n : ℕ) : (q.power (n+1)).Total := h.join _

theorem safe_each {J : Type} (f : J → Open ar P) (L : List J) (h : ∀ i, (f i).Safe) :
    (each f L).Safe := by
  induction L with
  | nil => exact safe_unit
  | cons i _ ih => exact (h i).join ih

theorem positive_each {J : Type} (f : J → Open ar P) (L : List J)
    (h : ∀ i ∈ L, (f i).Positive) : (each f L).Positive := by
  induction L with
  | nil => exact positive_unit
  | cons i L ih =>
    exact (h i List.mem_cons_self).join (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem safe_fresh (r : CQ ar) (hr : r.Safe) : (fresh P r).Safe :=
  fun y => (hr y).rename Sum.inr

theorem positive_fresh (r : CQ ar) (hr : r.Positive) : (fresh P r).Positive :=
  Body.Positive.rename hr Sum.inr

end Open

variable {I : Type} (F : Form I)

theorem safe_singleB (S : Finset I) : (singleB S).Safe := by
  intro v
  exact ⟨⟨some S,id⟩,List.mem_cons_self,v,rfl⟩

theorem positive_singleB (S : Finset I) (h : S ≠ ∅) : (singleB S).Positive := by
  intro a ha
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
  have eq : a = ⟨some S,id⟩ := List.mem_singleton.mp ha
  subst a
  exact ⟨⟨i,hi⟩⟩

theorem safe_extras : (extras F).Safe :=
  Open.safe_each _ _ (fun S => Open.safe_fresh _ (safe_singleB S))

theorem positive_extras (h : ∀ S ∈ F.pos, S ≠ ∅) : (extras F).Positive :=
  Open.positive_each _ F.pos (fun S hs => Open.positive_fresh _ (positive_singleB S (h S hs)))

variable [Fintype I]

theorem safe_singleA (S : Finset I) : (singleA S).Safe := by
  intro y
  change Others S at y
  refine ⟨⟨none,wire S⟩,List.mem_cons_self,y.val,?_⟩
  exact dif_neg y.property

theorem positive_singleA [Nonempty I] (S : Finset I) : (singleA S).Positive := by
  intro a ha
  have eq : a = ⟨none,wire S⟩ := List.mem_singleton.mp ha
  subst a
  exact inferInstanceAs (Nonempty I)

theorem safe_base : (base F).Safe := by
  intro v
  exact ⟨full,List.mem_cons_self,v,rfl⟩

theorem positive_base [Nonempty I] (h : ∀ S ∈ F.pos, S ≠ ∅) : (base F).Positive := by
  intro a ha
  change a ∈ full :: F.pos.map part at ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact inferInstanceAs (Nonempty I)
  obtain ⟨S,hS,rfl⟩ := List.mem_map.mp ha
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (h S hS)
  exact ⟨⟨i,hi⟩⟩

theorem total_anchor : (anchor F).Total := fun i => (safe_base F i).rename Sum.inl
theorem safe_anchor : (anchor F).Safe := fun v => Empty.elim v

theorem safe_left : (left F).Safe := by
  apply Open.Safe.close
  · exact (Open.safe_fresh _ (safe_base F)).power _
  · exact fun v => Empty.elim v

theorem safe_right : (right F).Safe := by
  have armsOk : (arms F).Safe := Open.safe_each singleA F.neg safe_singleA
  have centerOk : ((anchor F).power F.copies).Total := (total_anchor F).power F.neg.length
  exact ((((safe_anchor F).power _).join armsOk).join (safe_extras F)).close
    ((centerOk.join _).join _)

variable [Nonempty I]

theorem positive_left (h : ∀ S ∈ F.pos, S ≠ ∅) : (left F).Positive :=
  (Open.positive_fresh (P:=Empty) _ (positive_base F h)).power _

theorem positive_right (h : ∀ S ∈ F.pos, S ≠ ∅) : (right F).Positive := by
  have armsOk : (arms F).Positive := Open.positive_each singleA F.neg (fun S _ => positive_singleA S)
  have centerOk : (anchor F).Positive := Body.Positive.rename (positive_base F h) Sum.inl
  exact ((centerOk.power F.copies).join armsOk).join (positive_extras F h)

#print axioms safe_left
#print axioms safe_right
#print axioms positive_left
#print axioms positive_right
end
end Bag.Raw
