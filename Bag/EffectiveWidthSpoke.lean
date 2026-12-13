import Bag.EffectiveWidthJoin
import Bag.EffectivePorts

/- Two central bags, {x,y,c} and {y,z,c}. Each private corridor is
   attached to a central bag containing its public endpoint and then
   decomposed in order, with c carried all the way to the far end. -/
namespace Bag.Raw.Width.Spoke
open scoped Classical
open Finset
noncomputable section

variable {I P Y : Type} {n : ℕ}

abbrev Index (I : Type) (n : ℕ) := Bool ⊕ I × Fin (n+2)
abbrev V (P Y : Type) := P ⊕ Unit ⊕ Y
abbrev hub : V P Y := .inr (.inl ())

variable (x y z : P) (port : I → P) (priv : I → Fin (n+1) → Y)

def endPt (i : I) : Bool ⊕ Fin (n+1) → V P Y :=
  Sum.elim (fun b => if b then hub else .inl (port i)) (fun j => .inr (.inr (priv i j)))

def pt (i : I) (j : ℕ) := endPt port priv i (Corridor.varAt n j)

def bags : Index I n → Finset (V P Y)
  | .inl b => {hub,.inl y,.inl (if b then z else x)}
  | .inr (i,j) => {hub,pt port priv i j.val,pt port priv i (j.val+1)}

theorem small (i : Index I n) : (bags x y z port priv i).card ≤ 3 := by
  have h (a b c : V P Y) : ({a,b,c} : Finset _).card ≤ 3 := by
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    simp
  rcases i with b|⟨i,j⟩ <;> exact h _ _ _

theorem has_hub (i : Index I n) : hub ∈ bags x y z port priv i := by
  rcases i with b|⟨i,j⟩ <;> exact mem_insert_self _ _

def up (s : Bool) : Index I n → Index I n
  | .inl _ => .inl s
  | .inr (i,j) =>
    if j.val = 0 then .inl (decide (port i = z))
    else .inr (i,⟨j.val-1,by omega⟩)

def depth (s : Bool) : Index I n → ℕ
  | .inl b => if b = s then 0 else 1
  | .inr (_,j) => j.val + 2

variable (cov : ∀ p : P, p = x ∨ p = y ∨ p = z)

include cov in
theorem previous (s : Bool) (i : I) (j : Fin (n+2)) :
    pt port priv i j.val ∈ bags x y z port priv (up z port s (.inr (i,j))) := by
  rw [up]
  split
  · next h =>
    rw [h]
    have hp : port i = y ∨ port i = (if decide (port i = z) then z else x) := by
      by_cases p : port i = z
      · exact .inr (by simp [p])
      rcases cov (port i) with e|e|e
      · exact .inr (by simp [p,e.symm])
      · exact .inl e
      · contradiction
    simp only [pt,Corridor.var_zero,endPt,Sum.elim_inl, Bool.false_eq_true,↓reduceIte]
    exact mem_insert_of_mem (mem_insert.mpr (hp.imp (congrArg Sum.inl)
      (fun e => mem_singleton.mpr (congrArg Sum.inl e))))
  · next h =>
    apply mem_insert_of_mem
    apply mem_insert_of_mem
    apply mem_singleton.mpr
    exact congrArg (pt port priv i) (show j.val = j.val-1+1 by omega)

include cov in
theorem new_private (s : Bool) (i : I) (j : Fin (n+2)) (w : V P Y)
    (h : w ∈ bags x y z port priv (.inr (i,j)))
    (e : w ∉ bags x y z port priv (up z port s (.inr (i,j)))) :
    ∃ p : Fin (n+1), p.val = j.val ∧ w = .inr (.inr (priv i p)) := by
  rcases mem_insert.mp h with rfl|h
  · exact False.elim (e (has_hub _ _ _ _ _ _))
  rcases mem_insert.mp h with rfl|h
  · exact False.elim (e (previous x y z port priv cov s i j))
  have eq : w = pt port priv i (j.val+1) := mem_singleton.mp h
  by_cases p : j.val < n+1
  · refine ⟨⟨j.val,p⟩,rfl,eq.trans ?_⟩
    exact congrArg (endPt port priv i) (Corridor.var_inside ⟨j.val,p⟩)
  · have hlast : j.val+1 = n+2 := by omega
    rw [hlast,pt,Corridor.var_last] at eq
    exact False.elim (e (eq.symm ▸ has_hub _ _ _ _ _ _))


include cov in
theorem tree (inj : ∀ i k p q, priv i p = priv k q → i = k ∧ p = q) (s : Bool) :
    ∃ t : Tree (fun j => (· ∈ bags x y z port priv j)) (n+3), t.root = .inl s := by
  refine ⟨⟨.inl s,up z port s,depth s,?_,?_,?_⟩,rfl⟩
  · rintro (b|⟨i,j⟩)
    · rw [depth]; split <;> omega
    · rw [depth]; omega
  · rintro (b|⟨i,j⟩) h
    · have ne : b ≠ s := fun e => h (congrArg Sum.inl e)
      simp [up,depth,ne]
    · rw [up,depth]
      split
      · rw [depth]; split <;> omega
      · rw [depth]; dsimp; omega
  · intro i j w ne hi hj
    by_contra failure
    have notUp (m : Index I n) (h : ¬ (m ≠ .inl s ∧ w ∈ bags x y z port priv (up z port s m)))
        (e : m ≠ .inl s) : w ∉ bags x y z port priv (up z port s m) := fun a => h ⟨e,a⟩
    have ni := notUp i (fun h => failure (.inl h))
    have nj := notUp j (fun h => failure (.inr h))
    rcases i with a|⟨i,r⟩ <;> rcases j with b|⟨j,t⟩
    · by_cases ea : a = s
      · subst a
        exact nj ne.symm hi
      · by_cases eb : b = s
        · subst b
          exact ni ne hj
        · cases a <;> cases b <;> cases s <;> simp_all
    · obtain ⟨p,_,rfl⟩ := new_private x y z port priv cov s j t w hj (nj (by simp))
      simp [bags,hub] at hi
    · obtain ⟨p,_,rfl⟩ := new_private x y z port priv cov s i r w hi (ni (by simp))
      simp [bags,hub] at hj
    · obtain ⟨p,ep,rfl⟩ := new_private x y z port priv cov s i r w hi (ni (by simp))
      obtain ⟨q,eq,e⟩ := new_private x y z port priv cov s j t _ hj (nj (by simp))
      obtain ⟨rfl,rfl⟩ := inj i j p q (Sum.inr.inj (Sum.inr.inj e))
      exact ne (by rw [show r = t from Fin.ext (ep.symm.trans eq)])

#print axioms tree
end
end Bag.Raw.Width.Spoke
