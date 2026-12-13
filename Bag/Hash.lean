import Bag.Lengths
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi

namespace Bag.Sample
open Finset Real
open scoped Classical
noncomputable section

instance bins_ne (u : ℕ) : NeZero (bins u) := ⟨(bins_pos u).ne'⟩

namespace Hash
variable {ι : Type} (d : ι → ℕ)
abbrev Tables := (i : ι) → ZMod (bins (d i))

def shift (i : ι) (r : ZMod (bins (d i))) : Equiv.Perm (Tables d) :=
  Equiv.piCongrRight (Function.update (fun k => Equiv.refl (ZMod (bins (d k)))) i
    (Equiv.addRight r))

theorem shift_self (f : Tables d) (i : ι) (r : ZMod (bins (d i))) :
    shift d i r f i = f i + r := by
  change (Function.update (fun k => Equiv.refl (ZMod (bins (d k)))) i
    (Equiv.addRight r) i) (f i) = _
  rw [Function.update_self]; rfl

theorem shift_other (f : Tables d) {i j : ι} (ne : i ≠ j) (r : ZMod (bins (d i))) :
    shift d i r f j = f j := by
  change (Function.update (fun k => Equiv.refl (ZMod (bins (d k)))) i
    (Equiv.addRight r) j) (f j) = _
  rw [Function.update_of_ne ne.symm]; rfl

theorem collide [Fintype ι] {i j : ι} (ne : i ≠ j) :
    (∑ f : Tables d, if (f i).val = (f j).val then (1:ℝ) else 0) ≤
      (Fintype.card (Tables d):ℝ) * (1 / (bins (d i):ℝ)) := by
  let w := fun f : Tables d => if (f i).val = (f j).val then (1:ℝ) else 0
  have one (f : Tables d) : (∑ r : ZMod (bins (d i)), w (shift d i r f)) ≤ 1 := by
    simp only [w,shift_self,shift_other d f ne]
    rw [sum_boole,Nat.cast_le_one]
    apply card_le_one.mpr
    intro r hr t ht
    have eq := (mem_filter.mp hr).2.trans (mem_filter.mp ht).2.symm
    exact add_left_cancel (ZMod.val_injective _ eq)
  have cap := sum_le_sum (s:=univ) (fun f _ => one f)
  rw [sum_comm] at cap
  simp only [Equiv.sum_comp,sum_const,card_univ,nsmul_eq_mul,ZMod.card,mul_one] at cap
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (bins_real _),mul_comm]
  exact cap
end Hash

namespace Var
variable {s : Sample}

def rep (a : s.Var) (i : s.Ω) := (Quotient.mk (show Setoid s.Ω from a) i).out

theorem represents (a : s.Var) (i : s.Ω) : a.same (a.rep i) i :=
  Quotient.eq.mp (Quotient.out_eq _)

theorem rep_eq {a : s.Var} {i j : s.Ω} (h : a.same i j) : a.rep i = a.rep j :=
  congrArg Quotient.out (Quotient.eq.mpr h)

variable (z m : s.Var)
def key := z ⊔ s.obs (z.length m)
abbrev Tables := Hash.Tables (z.length m)
def codeword (f : z.Tables m) (i : s.Ω) : Word :=
  ⟨z.length m i,(f ((z.key m).rep i)).val⟩
def hash (f : z.Tables m) := s.obs (z.codeword m f)

theorem key_size (i : s.Ω) : z.length m ((z.key m).rep i) = z.length m i :=
  (joint.mp ((z.key m).represents i)).2

theorem key_code (f : z.Tables m) : z.hash m f ≤ z.key m := by
  apply le
  intro i j h
  change z.codeword m f i = z.codeword m f j
  have e : z.length m i = z.length m j := (joint.mp h).2
  have h' := congrArg (fun u => (f u).val) (rep_eq h)
  simp only [codeword,e,h']

theorem code_short (f : z.Tables m) (i : s.Ω) :
    (f ((z.key m).rep i)).val < bins (z.length m i) := by
  have k := ZMod.val_lt (f ((z.key m).rep i))
  exact k.trans_eq (congrArg bins (z.key_size m i))

theorem ceilings (f : z.Tables m) {δ : ℝ} (d : 0 < δ) :
    H (z.hash m f) ≤ extra δ + log 2 + (1+δ)*C z m ∧
    C (z.hash m f) z ≤ extra δ + δ*C z m := by
  refine ⟨z.message_ent m _ (z.code_short m f) d,?_⟩
  have cut := c_mono (c:=z) (z.key_code m f)
  rw [key,sup_comm,show C (s.obs (z.length m) ⊔ z) z = C (s.obs (z.length m)) z by
    simp only [C,sup_assoc,sup_idem]] at cut
  exact cut.trans ((che _ _).trans (z.length_ent m d))

theorem collision {i j : s.Ω} (ne : ¬ z.same i j) :
    (∑ f : z.Tables m, if (z.hash m f).same j i then (1:ℝ) else 0) ≤
      (Fintype.card (z.Tables m):ℝ) * (exp 1 * z.prob m i) := by
  have diff : (z.key m).rep i ≠ (z.key m).rep j := by
    intro eq
    have a := (z.key m).represents i
    rw [eq] at a
    exact ne (joint.mp (trans (sym a) ((z.key m).represents j))).1
  have c := Hash.collide (z.length m) diff
  have cap := mul_le_mul_of_nonneg_left (z.cheap m i)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card (z.Tables m)))
  have size : (bins (z.length m ((z.key m).rep i)):ℝ) = (bins (z.length m i):ℝ) := by
    rw [key_size]
  rw [← size] at cap
  refine le_trans (sum_le_sum ?_) (c.trans cap)
  intro f _
  by_cases h : (z.hash m f).same j i
  · have h' := congrArg Sigma.snd (show z.codeword m f j = z.codeword m f i from h)
    dsimp only [codeword] at h'
    rw [if_pos h,if_pos h'.symm]
  rw [if_neg h]; split <;> norm_num

end Var
end
end Bag.Sample
