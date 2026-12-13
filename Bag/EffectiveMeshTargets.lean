import Bag.EffectiveMeshPeaks

namespace Bag.Effective.Mesh.Grid
open Finset
open scoped Classical
noncomputable section

variable {I W D : Type} (b : Plan I W) (π : W → Finset I) (d : Form.DB I D)
  [Fintype I] [Fintype W] [Fintype D]

def A := (∑ w, d.size (π w)) + (∑ _ : W, ∑ r, d.A r) + 1

theorem A_pos : 0 < A π d := Nat.succ_pos _

def Pvalue (l : List I) : X π D → ℕ
  | .inr (.inr ⟨w,v⟩) => coeff b (A π d) l w * d.B (π w) v
  | _ => 0

def Nvalue (l : List I) : X π D → X π D → ℕ
  | .inr (.inl r), .inr (.inr ⟨w,v⟩) =>
    coeff b (A π d) l w * (if Form.restrict (π w) r = v then d.A r else 0)
  | _, _ => 0

theorem P_on (l : List I) (r : I → D) :
    Pvalue b π d l (atCell π r (b.node l)) =
      peak b (A π d) l * d.B (π (b.node l)) (Form.restrict (π (b.node l)) r) := by
  simp only [Pvalue,atCell,cell,coeff_eq]

theorem N_on (l : List I) (r : I → D) :
    Nvalue b π d l (enc π r) (atCell π r (b.node l)) = peak b (A π d) l * d.A r := by
  simp only [Nvalue,atCell,enc,cell,coeff_eq,if_true]

theorem Psize (l : List I) (h : 0 < d.size (π (b.node l))) :
    ∑ z, Pvalue b π d l z ≤ 2 * peak b (A π d) l * d.size (π (b.node l)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [Pvalue,sum_const_zero,zero_add,←mul_sum]
  exact concentrate (A π d) (f:=fun w => d.size (π w))
    (g:=coeff b (A π d) l) (b.node l) _ (A_pos π d)
    (by simp only [A]; omega) (coeff_eq ..) h (fun _ hx => off b _ (A_pos π d) hx)

theorem P_le (hd : d.IsSet) (l : List I) (z : X π D) :
    Pvalue b π d l z ≤ peak b (A π d) l := by
  rcases z with e | r | ⟨w,v⟩
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact (Nat.mul_le_mul (coeff_le b _ (A_pos π d) l w) (hd.2 _ v)).trans (mul_one _).le

theorem Nsize (hd : d.IsSet) (l : List I) (r : I → D) :
    ∑ z, Nvalue b π d l (enc π r) z ≤ Fintype.card W * peak b (A π d) l := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [Nvalue,enc,sum_const_zero,zero_add,←mul_sum,Fintype.sum_ite_eq]
  rw [←card_univ,← Nat.nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun w _ =>
    (Nat.mul_le_mul (coeff_le b _ (A_pos π d) l w) (hd.1 r)).trans (mul_one _).le

theorem Ndeg (l : List I) (r : I → D) (hr : d.A r = 1)
    (h : 0 < d.degree (π (b.node l)) r) :
    ∑ z, Nvalue b π d l (enc π r) z * ∑ a, Nvalue b π d l a z ≤
      2 * peak b (A π d) l ^ 2 * d.degree (π (b.node l)) r := by
  have step (w : W) :
      (∑ v, Nvalue b π d l (enc π r) (cell π w v) * ∑ a, Nvalue b π d l a (cell π w v)) =
        coeff b (A π d) l w ^ 2 * d.degree (π w) r := by
    simp only [Nvalue,enc,cell,hr,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Fintype.sum_ite_eq]
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [sum_const_zero,zero_add,add_zero,mul_sum,mul_ite,mul_zero,Form.DB.degree,sq,mul_assoc]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [show ∀ t, Nvalue b π d l (enc π r) (.inl t) = 0 from fun _ => rfl,
    show ∀ t, Nvalue b π d l (enc π r) (.inr (.inl t)) = 0 from fun _ => rfl,
    zero_mul,sum_const_zero,zero_add]
  simp only [cell] at step
  simp only [step]
  apply concentrate (A π d) (f:=fun w => d.degree (π w) r)
    (g:=fun w => coeff b (A π d) l w ^ 2) (b.node l) _ (A_pos π d) _ _ h
  · intro w hw
    rw [sq,sq,←mul_assoc]
    exact Nat.mul_le_mul (off b _ (A_pos π d) hw) (coeff_le b _ (A_pos π d) _ _)
  · calc
      _ ≤ ∑ _ : W, ∑ t, d.A t := by
        apply sum_le_sum
        intro w _
        unfold Form.DB.degree
        exact sum_le_sum fun t _ => by split <;> simp
      _ ≤ _ := by unfold A; omega
  · simp only [coeff_eq]

#print axioms Psize
#print axioms Nsize
#print axioms Ndeg
end
end Bag.Effective.Mesh.Grid
