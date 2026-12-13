import Bag.EffectiveTripleBase

/- A finite set-valued table with plug-in first rows. The source of any
   matched path of 4b+1 rows has height zero. From a port on, all the
   remaining choices are forced. This proof applies to arbitrary feeds. -/
namespace Bag.Raw.Triple
open scoped Classical
noncomputable section
variable {D P V : Type} {b : ℕ}

abbrev Node (D P : Type) (b : ℕ) :=
  D ⊕ (P × Fin (4*b+1)) ⊕ (P × Fin (4*b)) ⊕ D

def point (p : P) (i : Fin (4*b+1)) : Node D P b := .inr (.inl (p,i))
def port (p : P) : Node D P b := point p 0
def mark (p : P) (i : Fin (4*b)) : Node D P b := .inr (.inr (.inl (p,i)))
def seed (x : D) : Node D P b := .inr (.inr (.inr x))

structure Network (D P : Type) (b : ℕ) where
  pos : 0 < b
  code : P → Word b
  feed : Node D P b → D → P → Prop

variable (s : Network D P b)

def Edge (u v w : Node D P b) : Prop :=
  match v with
  | .inl x => ∃ p, w = port p ∧ s.feed u x p
  | .inr (.inl (p,i)) => ∃ j : Fin (4*b), i = j.castSucc ∧
      w = point p j.succ ∧ u = mark p (shade (s.code p) j)
  | .inr (.inr _) => False

def table : Input ternary (Node D P b) := fun _ f =>
  if Edge s (f 0) (f 1) (f 2) then 1 else 0

theorem isSet : IsSet (table s) := by intro r x; unfold table; split <;> decide

def height : Node D P b → ℕ
  | .inl _ => 0
  | .inr (.inl (_,i)) => i.val + 1
  | .inr (.inr _) => 1

theorem step {u v w : Node D P b} (h : Edge s u v w) :
    height w = height v + 1 ∧ height w ≤ 4*b+1 := by
  rcases v with x|⟨p,i⟩|z
  · obtain ⟨t,rfl,_⟩ := h
    simp [height,port,point]
  · obtain ⟨j,rfl,rfl,_⟩ := h
    simp [height,point]
  · exact False.elim h

def prev (w : Word b) (v : Node D P b) (y : Aux w → Node D P b) (i : Fin (4*b)) :=
  if h : i.val = 0 then v else y (.inl ⟨i.val - 1,by omega⟩)

def Walk (w : Word b) (v : Node D P b) (y : Aux w → Node D P b) :=
  ∀ i, Edge s (y (.inr (Set.rangeFactorization (shade w) i))) (prev w v y i) (y (.inl i))

theorem weight (w : Word b) (u : V) (x : V → Node D P b) (y : Aux w → Node D P b) :
    Body.wt (tag w u).body (table s) (Sum.elim x y) =
    if Walk s w (x u) y then 1 else 0 := by
  have rwline (i : Fin (4*b)) :
      table s (line w u i).sym (Sum.elim x y ∘ (line w u i).args) =
      if Edge s (y (.inr (Set.rangeFactorization (shade w) i)))
        (prev w (x u) y i) (y (.inl i)) then 1 else 0 := by
    by_cases hi : i.val = 0 <;> simp [table,line,row,vec,start,prev,hi]
  unfold Body.wt
  split
  next h =>
    apply List.prod_eq_one
    intro n hn
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hn
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact (rwline i).trans (if_pos (h i))
  next h =>
    unfold Walk at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    refine List.prod_eq_zero_iff.mpr (List.mem_map.mpr
      ⟨line w u i,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩)
    exact (rwline i).trans (if_neg hi)

theorem tall {w : Word b} {v : Node D P b} {y : Aux w → Node D P b}
    (h : Walk s w v y) : height v ≤ 1 := by
  have aux (i : Fin (4*b)) : height (prev w v y i) = height v + i.val := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero => simp [prev]
    | succ i ih =>
      have il : i < 4*b := by omega
      have e : prev w v y ⟨i+1,hi⟩ = y (.inl ⟨i,il⟩) := by simp [prev]
      rw [e,(step s (h ⟨i,il⟩)).1,ih il]; rfl
  let i : Fin (4*b) := ⟨4*b-1,by have := s.pos; omega⟩
  have t := step s (h i)
  rw [aux] at t
  have := s.pos
  simp only [i] at t
  omega

def fixed (w : Word b) (p : P) : Aux w → Node D P b :=
  Sum.elim (fun i => point p i.succ) (fun i => mark p i.val)

theorem fixed_prev (w : Word b) (p : P) (i : Fin (4*b)) :
    prev (D:=D) w (port p) (fixed w p) i = point p i.castSucc := by
  unfold prev
  split
  next e => rw [show i.castSucc = 0 from Fin.ext e]; rfl
  next e =>
    change point p (Fin.succ _) = point p _
    congr 1
    apply Fin.ext; simp; omega

theorem fixed_walk (p : P) : Walk s (s.code p) (port p) (fixed (s.code p) p) := by
  intro i
  rw [fixed_prev]
  exact ⟨i,rfl,rfl,rfl⟩

theorem forced {w : Word b} {p : P} {y : Aux w → Node D P b}
    (h : Walk s w (port p) y) : w = s.code p ∧ y = fixed w p := by
  have aux (i : Fin (4*b)) :
      y (.inl i) = point p i.succ ∧
      y (.inr (Set.rangeFactorization (shade w) i)) = mark p (shade (s.code p) i) := by
    have step' (j : Fin (4*b)) (e : prev w (port p) y j = point p j.castSucc) :
        y (.inl j) = point p j.succ ∧
        y (.inr (Set.rangeFactorization (shade w) j)) = mark p (shade (s.code p) j) := by
      have l := h j
      rw [e] at l
      obtain ⟨k,g,a,c⟩ := l
      obtain rfl : j = k := Fin.castSucc_injective _ g
      exact ⟨a,c⟩
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero => apply step'; simp [prev,port]
    | succ i ih =>
      apply step'
      have il : i < 4*b := by omega
      have e : prev w (port p) y ⟨i+1,hi⟩ = y (.inl ⟨i,il⟩) := by simp [prev]
      rw [e,(ih il).1]; rfl
  have eq : w = s.code p := by
    apply read_word
    intro i j e
    have g : Set.rangeFactorization (shade w) i = Set.rangeFactorization (shade w) j :=
      Subtype.ext e
    have g' := (aux i).2
    rw [g,(aux j).2] at g'
    exact congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj g'.symm)))
  refine ⟨eq,?_⟩
  funext i
  rcases i with i|⟨v,j,rfl⟩
  · exact (aux i).1
  · subst w; exact (aux j).2

variable [Fintype D] [Fintype P]

theorem tag_port (w : Word b) (u : V) (x : V → Node D P b) (p : P)
    (e : x u = port p) :
    (tag w u).eval (table s) x = if s.code p = w then 1 else 0 := by
  unfold Open.eval
  rw [Finset.sum_eq_single (show (tag w u).Y → Node D P b from fixed w p)]
  · rw [weight,e]
    split
    next h => rw [if_pos (forced s h).1.symm]
    next h =>
      apply Eq.symm; apply if_neg
      rintro rfl
      exact h (fixed_walk s p)
  · intro y _ ne
    rw [weight,e,if_neg (fun h => ne (forced s h).2)]
  · simp

theorem tag_short (w : Word b) (u : V) (x : V → Node D P b)
    (h : 1 < height (x u)) : (tag w u).eval (table s) x = 0 := by
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [weight,if_neg (fun p => (not_le_of_gt h) (tall s p))]

#print axioms tag_port
#print axioms tag_short
end
end Bag.Raw.Triple
