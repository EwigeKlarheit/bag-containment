import Bag.Closure

namespace Bag.Sample
open Finset Real
open scoped Classical
noncomputable section

def pairLaw (s t : Sample) : Sample where
  Ω := s.Ω × t.Ω
  p w := s.p w.1 * t.p w.2
  pos w := mul_pos (s.pos _) (t.pos _)
  norm := by simp only [Fintype.sum_prod_type,← mul_sum,t.norm,mul_one,s.norm]

namespace Var
variable {s t : Sample}

def independentPair (a : s.Var) (b : t.Var) : (s.pairLaw t).Var :=
  pull (t:=s.pairLaw t) (s:=s) Prod.fst a ⊔ pull (t:=s.pairLaw t) (s:=t) Prod.snd b

theorem pair_mass (a : s.Var) (b : t.Var) (i : s.Ω) (j : t.Ω) :
    (independentPair a b).mass (i,j) = a.mass i * b.mass j := by
  rw [mass_iff,mass_iff,mass_iff]
  change (∑ w : s.Ω × t.Ω, if (independentPair a b).same w (i,j)
    then s.p w.1 * t.p w.2 else 0) = _
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl (fun k _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun l _ => ?_)
  have h : (independentPair a b).same (k,l) (i,j) ↔ a.same k i ∧ b.same l j := Iff.rfl
  by_cases g : a.same k i <;> simp [h,g]

theorem pair_entropy (a : s.Var) (b : t.Var) :
    H (independentPair a b) = H a + H b := by
  rw [height,height,height,mean,mean,mean]
  change (∑ w : s.Ω × t.Ω, s.p w.1*t.p w.2 * -log ((independentPair a b).mass w)) = _
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i, ∑ j, ((s.p i * -log (a.mass i))*t.p j + s.p i*(t.p j * -log (b.mass j))) := by
      refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
      rw [pair_mass,log_mul (a.mpos i).ne' (b.mpos j).ne']
      ring
    _ = _ := by
      simp only [sum_add_distrib,← mul_sum,t.norm,mul_one,← sum_mul,s.norm,one_mul]

theorem pair_joint (a c : s.Var) (b d : t.Var) :
    independentPair (a⊔c) (b⊔d) = independentPair a b ⊔ independentPair c d := by
  simp only [independentPair,pull_sup,sup_assoc,sup_left_comm]

theorem pair_names (a : ℕ → s.Var) (b : ℕ → t.Var) (S : Bundle) :
    S.sup (fun i => independentPair (a i) (b i)) = independentPair (S.sup a) (S.sup b) := by
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.sup_empty]
    exact (sup_bot_eq (⊥:(s.pairLaw t).Var)).symm
  | insert i S _ ih => rw [sup_insert,sup_insert,sup_insert,ih,pair_joint]

end Var
variable {s : Sample} (x : ℕ → s.Var)

def replicate : ℕ → Model
  | 0 => ⟨s,x,⊥⟩
  | n+1 => let p := replicate n
           ⟨s.pairLaw p.s,fun i => Var.independentPair (x i) (p.x i),⊥⟩

theorem pack (S : Bundle) (n : ℕ) : H ((replicate x n).join S) = ((n:ℝ)+1)*H (S.sup x) := by
  induction n with
  | zero => simp [replicate,Model.join]; rfl
  | succ n ih =>
    change H (S.sup (fun i => Var.independentPair (x i) ((replicate x n).x i))) = _
    rw [Var.pair_names,Var.pair_entropy]
    unfold Model.join at ih
    rw [ih,Nat.cast_succ]; ring

theorem rep_cost (S : Bundle) (n : ℕ) : (replicate x n).cost S = ((n:ℝ)+1)*H (S.sup x) := by
  have nil : (replicate x n).t = ⊥ := by cases n <;> rfl
  rw [Model.cost,nil,c_bot,pack]

def startProfile : RateModel where
  p := replicate x
  bound S := ⟨H (S.sup x),fun n => (rep_cost x S n).le⟩

theorem original (S : Bundle) : (startProfile x).h S = H (S.sup x) :=
  ((startProfile x).limit S).unique ((Rate.linear _).congr (fun n => (rep_cost x S n).symm))

#print axioms original
end
end Bag.Sample
