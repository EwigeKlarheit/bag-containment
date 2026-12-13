import Bag.EffectiveMeshTargets
import Bag.EffectiveFiberAuxTable

namespace Bag.Effective.Mesh.Grid
open Finset
open scoped Classical
noncomputable section

variable {I W D : Type} (b : Plan I W) (π : W → Finset I) (d : Form.DB I D)
  [Fintype I] [Fintype W] [Fintype D]

def rise : X π D → ℕ
  | .inr (.inr ⟨w,_⟩) => up b (A π d) w
  | _ => 0

def fall : X π D → ℕ
  | .inr (.inr ⟨w,v⟩) => down b (A π d) w * d.B (π w) v
  | _ => 0

def gate : X π D → X π D → ℕ
  | .inr (.inl r), .inr (.inr ⟨w,v⟩) =>
    down b (A π d) w * (if Form.restrict (π w) r = v then d.A r else 0)
  | _, _ => 0

def point (z : X π D) := if origin π = z then (1:ℕ) else 0

def two (z : X π D) := point π z + if remote π = z then 1 else 0

def database : Raw.Input ar (X π D)
  | .T, h => if h false = origin π then Aux.live π d (h true) else point π (h true)
  | .M, h => if h (1 : Fin 3) = origin π then Aux.M π (h (0 : Fin 3)) (h (2 : Fin 3)) else point π (h (2 : Fin 3))
  | .B, h => Aux.B b π (h true)
  | .G, h => Aux.G π (h false) (h true)
  | .K, h => Aux.K π (h (0 : Fin 3)) (h (1 : Fin 3)) (h (2 : Fin 3))
  | .L, h => Aux.L π (h (0 : Fin 3)) (h (1 : Fin 3)) (h (2 : Fin 3))
  | .P0, h => rise b π d (h true)
  | .P1, h => fall b π d (h true)
  | .N0, h => rise b π d (h true)
  | .N1, h => gate b π d (h false) (h true)
  | .mark, h => if origin π = h (0 : Fin 3) ∧ remote π = h (1 : Fin 3) ∧ origin π = h (2 : Fin 3) then 1 else 0
  | .factor, h => two π (h true)

theorem P_power (l : List I) (z : X π D) :
    rise b π d z ^ (2 * idx b l) * fall b π d z = Pvalue b π d l z := by
  rcases z with e | r | ⟨w,v⟩ <;> simp only [rise,fall,Pvalue,mul_zero,coeff,mul_assoc]

theorem N_power (l : List I) (r z : X π D) :
    rise b π d z ^ (2 * idx b l) * gate b π d r z = Nvalue b π d l r z := by
  rcases r with e | r | ⟨w,v⟩ <;> rcases z with e | t | ⟨a,x⟩ <;>
    simp only [rise,gate,Nvalue,mul_zero,coeff,mul_assoc]

theorem real_slice :
    slice (idx b) (database b π d) (origin π) =
      Aux.table b π d (Pvalue b π d) (Nvalue b π d) := by
  unfold slice Aux.table
  congr 1
  · funext l z; exact P_power b π d l z
  · funext l r z; exact N_power b π d l r z

theorem dummy : diagonal b (slice (idx b) (database b π d) (remote π)) = 1 := by
  simp [diagonal,pick,slice,database,pair,tri,origin,remote,point]

theorem two_square : ∑ z : X π D, (two π z)^2 = 2 := by
  have split (z : X π D) : (two π z)^2 = point π z + if remote π = z then 1 else 0 := by
    unfold two point
    split_ifs with h k
    · exact False.elim (by rw [← h] at k; cases k)
    all_goals norm_num
  simp only [split,sum_add_distrib,point,Fintype.sum_ite_eq]

theorem marked_sum (f : X π D → X π D → X π D → ℕ) :
    ∑ t, ∑ s, ∑ c, database b π d .mark (tri t s c) * f t s c =
          f (origin π) (remote π) (origin π) := by
  simp [database,tri,ite_mul,ite_and]

theorem q_eq : q b (idx b) (database b π d) =
    left b (Aux.table b π d (Pvalue b π d) (Nvalue b π d)) := by
  unfold q
  simp only [mul_assoc]
  rw [marked_sum,real_slice,dummy]
  simp [database,pair,two,origin,remote,point]

theorem p_eq : p b (idx b) (database b π d) =
    2 * right b (Aux.table b π d (Pvalue b π d) (Nvalue b π d)) := by
  unfold p
  simp only [mul_assoc]
  rw [marked_sum,real_slice,dummy]
  simp only [database,pair,↓reduceIte,two_square,one_pow,one_mul]

#print axioms real_slice
#print axioms q_eq
#print axioms p_eq
end
end Bag.Effective.Mesh.Grid
