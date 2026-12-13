import Bag.EffectiveTracks
import Bag.EffectiveSubstitute

/- Real open CQ for a coloured arm. On a set network, weight one
   assignments are precisely directed walks with the given pattern. -/
namespace Bag.Raw.Corridor
open scoped Classical
noncomputable section
variable {A B T : Type} {n : ℕ}

abbrev binary (_ : Unit) := Bool

def netDB (s : Network A B T n) : Input binary (Node A B T n) :=
  fun _ x => if s.edge (x false) (x true) then 1 else 0

theorem net_set (s : Network A B T n) : IsSet (netDB s) := by
  intro r x; unfold netDB; split <;> omega

def varAt (n i : ℕ) : Bool ⊕ Fin (n+1) :=
  if i = 0 then .inl false
  else if h : i < n+2 then .inr ⟨i-1,by omega⟩
  else .inl true

@[simp] theorem var_zero : varAt n 0 = .inl false := by simp [varAt]
@[simp] theorem var_last : varAt n (n+2) = .inl true := by simp [varAt]
@[simp] theorem var_inside (i : Fin (n+1)) : varAt n (i.val+1) = .inr i := by
  simp [varAt,show i.val+1 < n+2 by omega]

def arc (P : Path n) (i : ℕ) : Atom binary (Bool ⊕ Fin (n+1)) :=
  ⟨(),fun b => if P.lvl i < P.lvl (i+1)
    then if b then varAt n (i+1) else varAt n i
    else if b then varAt n i else varAt n (i+1)⟩

def arm (P : Path n) : Open binary Bool where
  Y := Fin (n+1)
  body := (List.range (n+2)).map (arc P)

theorem bool_prod {X : Type} (L : List X) (p : X → Prop) [DecidablePred p] :
    (L.map (fun x => if p x then 1 else 0 : X → ℕ)).prod =
    (if ∀ x ∈ L, p x then 1 else 0) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons,List.prod_cons,ih]
    simp only [List.forall_mem_cons]
    split_ifs <;> grind

variable (s : Network A B T n)

theorem weight_arm (P : Path n) (f : Bool ⊕ Fin (n+1) → Node A B T n) :
    Body.wt (arm P).body (netDB s) f =
    if Walk P (f ∘ varAt n) s.edge then 1 else 0 := by
  let p (i : ℕ) := Step P i (f (varAt n i)) (f (varAt n (i+1))) s.edge
  have eq : Body.wt (arm P).body (netDB s) f =
      ((List.range (n+2)).map (fun i => if p i then 1 else 0 : ℕ → ℕ)).prod := by
    simp only [Body.wt, arm, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    by_cases h : P.lvl i < P.lvl (i+1) <;>
      simp [arc,netDB,Step,p,h]
  rw [eq,bool_prod]
  simp only [List.mem_range, Walk, p, Function.comp_apply]
  split_ifs <;> rfl

def fill (t : T) : Fin (n+1) → Node A B T n :=
  fun i => .inr (.inr (t,i))

theorem reconstruct (t : T) (x : Bool → Node A B T n)
    (z : x false = .inl (s.src t)) (e : x true = .inr (.inl (s.dst t))) :
    Sum.elim x (fill t) ∘ varAt n = s.atPos t := by
  funext i
  simp only [Function.comp_apply,varAt,Network.atPos]
  split_ifs <;> simp [fill,z,e]

def Fits (P : Path n) (x : Bool → Node A B T n) (t : T) : Prop :=
  x false = .inl (s.src t) ∧ x true = .inr (.inl (s.dst t)) ∧
  ∀ i, i ≤ n+2 → P.lvl i = (s.way t).lvl i

theorem witness (P : Path n) (x : Bool → Node A B T n)
    (y : Fin (n+1) → Node A B T n) :
    Walk P (Sum.elim x y ∘ varAt n) s.edge ↔ ∃ t, Fits s P x t ∧ y = fill t := by
  constructor
  · intro hw
    obtain ⟨t,ht⟩ := s.rigid P _ hw
    refine ⟨t,⟨?_,?_,fun i hi => (ht i hi).2⟩,?_⟩
    · simpa using (ht 0 (by omega)).1
    · simpa using (ht (n+2) le_rfl).1
    · funext i
      simpa [Network.atPos,show i.val+1 < n+2 by omega,fill] using
        (ht (i.val+1) (by omega)).1
  · rintro ⟨t,⟨z,e,h⟩,rfl⟩
    rw [reconstruct s t x z e]
    intro i hi
    unfold Step
    rw [h i (by omega),h _ hi]
    exact s.follow t i hi

theorem value_arm [Fintype A] [Fintype B] [Fintype T]
    (P : Path n) (x : Bool → Node A B T n) (u : ∀ t v, Fits s P x t → Fits s P x v → t = v) :
    (arm P).eval (netDB s) x = if ∃ t, Fits s P x t then 1 else 0 := by
  have eq : (arm P).eval (netDB s) x =
      ∑ y : Fin (n+1) → Node A B T n, if ∃ t, Fits s P x t ∧ y = fill t then 1 else 0 := by
    unfold Open.eval
    dsimp only [arm]
    congr 1
    · ext; simp
    funext y
    refine (weight_arm s P (Sum.elim x y)).trans ?_
    rw [witness]
    split_ifs <;> rfl
  rw [eq]
  split
  · rename_i h
    obtain ⟨t,h⟩ := h
    rw [Finset.sum_eq_single (fill t)]
    · exact if_pos ⟨t,h,rfl⟩
    · intro y _ ne
      exact if_neg (by
        rintro ⟨v,hv,rfl⟩
        exact ne (congrArg fill (u v t hv h)))
    · simp
  · rename_i h
    exact Finset.sum_eq_zero (fun y _ => if_neg (fun ⟨t,ht,_⟩ => h ⟨t,ht⟩))

#print axioms weight_arm
#print axioms value_arm
end
end Bag.Raw.Corridor
