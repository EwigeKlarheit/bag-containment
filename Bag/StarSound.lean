import Bag.StarForwardRows

/- Every occurrence in each list is retained in the products and in the
   entropy sums. In particular the two lists may have repeated scopes. -/
namespace Bag.Form
open Finset Real Sample
open scoped Classical
noncomputable section

variable {I D : Type} [Fintype I] [Fintype D]
namespace Forward
variable {s : Sample} (y : s.Ω → I → D) (d : DB I D)

private theorem pos_parts {a b : ℕ} (pos : 0 < a * b) : 0 < a ∧ 0 < b := by
  constructor
  · exact Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at pos; exact lt_irrefl _ pos)
  · exact Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at pos; exact lt_irrefl _ pos)

private theorem split_prod {α : Type} (f : α → ℕ) (L : List α)
    (pos : 0 < (L.map f).prod) : ∀ a ∈ L, 0 < f a := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [List.map_cons,List.prod_cons] at pos
    have pos := pos_parts pos
    intro a ha
    rcases List.mem_cons.mp ha with rfl|m
    · exact pos.1
    exact ih pos.2 a m

omit [Fintype I] in
theorem sizes (L : List (Finset I)) (good : ∀ S ∈ L, ∀ i, 0 < d.B S (restrict S (y i))) :
    0 < (L.map d.size).prod ∧ evalList (coords y) L ≤ log ((L.map d.size).prod : ℝ) := by
  induction L with
  | nil => simp [evalList]
  | cons S L ih =>
    obtain ⟨pa,ha⟩ := log_size y d S (good S (List.mem_cons_self ..))
    obtain ⟨pb,hb⟩ := ih (fun T m => good T (List.mem_cons_of_mem _ m))
    rw [List.map_cons,List.prod_cons,Nat.cast_mul,
      log_mul (by exact_mod_cast pa.ne') (by exact_mod_cast pb.ne')]
    exact ⟨Nat.mul_pos pa pb,add_le_add ha hb⟩

def degrees (L : List (Finset I)) (z : I → D) := (L.map fun S => d.degree S z).prod

theorem negatives (L : List (Finset I)) (inj : Function.Injective y)
    (good : ∀ i, 0 < d.A (y i)) :
    (∀ i, 0 < degrees d L (y i)) ∧
    (L.length : ℝ) * s.rowEntropy ≤ evalList (coords y) L +
      s.mean (fun i => log (degrees d L (y i) : ℝ)) := by
  induction L with
  | nil => simp [evalList,degrees,mean_const]
  | cons S L ih =>
    obtain ⟨pa,ha⟩ := log_degree y d S inj good
    obtain ⟨pb,hb⟩ := ih
    refine ⟨fun i => Nat.mul_pos (pa i) (pb i),?_⟩
    have eq (i : s.Ω) : log (degrees d (S::L) (y i) : ℝ) =
        log (d.degree S (y i) : ℝ) + log (degrees d L (y i) : ℝ) := by
      change log ((↑(d.degree S (y i) * degrees d L (y i))) : ℝ) = _
      rw [Nat.cast_mul,log_mul (by exact_mod_cast (pa i).ne') (by exact_mod_cast (pb i).ne')]
    have ex : evalList (coords y) (S::L) = H (S.sup (coords y)) + evalList (coords y) L := rfl
    simp only [eq,ex,mean_add,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith only [ha,hb]

variable (F : Form I)

def summand (z : I → D) := (F.weight d z)^F.copies * degrees d F.neg z

theorem log_summands (pw : ∀ i, 0 < F.weight d (y i))
    (pd : ∀ i, 0 < degrees d F.neg (y i))
    (cap : ∑ i, summand d F (y i) ≤ ∑ z, summand d F z) :
    0 < ∑ z, summand d F z ∧ s.rowEntropy +
      ((F.copies : ℝ) * s.mean (fun i => log (F.weight d (y i) : ℝ)) +
        s.mean (fun i => log (degrees d F.neg (y i) : ℝ))) ≤
      log ((∑ z, summand d F z) : ℕ) := by
  have t := s.log_partition (fun i => summand d F (y i))
    (fun i => Nat.mul_pos (pow_pos (pw i) _) (pd i)) _ cap
  have eq (i : s.Ω) : log (summand d F (y i) : ℝ) =
      (F.copies : ℝ) * log (F.weight d (y i) : ℝ) + log (degrees d F.neg (y i) : ℝ) := by
    rw [summand,Nat.cast_mul,log_mul (by exact_mod_cast (pow_pos (pw i) F.copies).ne')
      (by exact_mod_cast (pd i).ne'),Nat.cast_pow,log_pow]
  simpa only [eq,mean_add,mean_scale] using t

/-- The entropy comparison for any injective enumeration of the positive
    rows whose sampling weights attain the left variational identity. -/
theorem compare (inj : Function.Injective y) (pw : ∀ i, 0 < F.weight d (y i))
    (cap : ∑ i, summand d F (y i) ≤ ∑ z, summand d F z)
    (gibbs : log ((∑ z, F.weight d z) : ℕ) = s.rowEntropy +
      s.mean (fun i => log (F.weight d (y i) : ℝ))) :
    0 < F.right d ∧ log (F.left d : ℝ) - log (F.right d : ℝ) ≤
      evalList (coords y) F.neg - evalList (coords y) F.pos := by
  have factors (i : s.Ω) := pos_parts (pw i)
  obtain ⟨ps,hs⟩ := sizes y d F.pos (fun S m i =>
    split_prod (fun S => d.B S (restrict S (y i))) F.pos (factors i).2 S m)
  obtain ⟨pd,hd⟩ := negatives y d F.neg inj (fun i => (factors i).1)
  obtain ⟨pr,hr⟩ := log_summands y d F pw pd cap
  refine ⟨Nat.mul_pos pr ps,?_⟩
  have left_eq : log (F.left d : ℝ) = s.rowEntropy + (F.neg.length : ℝ) * s.rowEntropy +
      (F.copies : ℝ) * s.mean (fun i => log (F.weight d (y i) : ℝ)) := by
    rw [left,Nat.cast_pow,log_pow,gibbs,copies,Nat.cast_add,Nat.cast_one]; ring
  have right_eq : log (F.right d : ℝ) = log ((∑ z, summand d F z) : ℕ) +
      log ((F.pos.map d.size).prod : ℝ) := by
    change log ((↑((∑ z, summand d F z) * (F.pos.map d.size).prod)) : ℝ) = _
    rw [Nat.cast_mul,log_mul (by exact_mod_cast pr.ne') (by exact_mod_cast ps.ne')]
  rw [left_eq,right_eq]
  linarith only [hd,hr,hs]

end Forward

variable (F : Form I) (d : DB I D)

/-- Quantitative forward implication. All coordinates in the resulting
    sample are observations with values in the original database domain. -/
theorem gap (positive : 0 < F.left d) :
    0 < F.right d ∧ ∃ (s : Sample) (y : s.Ω → I → D),
      log (F.left d : ℝ) - log (F.right d : ℝ) ≤
        evalList (Forward.coords y) F.neg - evalList (Forward.coords y) F.pos := by
  have nz : 0 < ∑ z, F.weight d z := by
    by_contra! e
    simp [left,Nat.eq_zero_of_le_zero e,copies] at positive
  let w := F.weight d
  obtain ⟨p,q⟩ := Forward.compare (Forward.row w nz) d F
    (Forward.injective w nz) (Forward.row_pos w nz)
    (Forward.restrict_sum w nz _) (Forward.variational w nz)
  exact ⟨p,Forward.sample w nz,Forward.row w nz,q⟩

/-- A noncontainment witness yields an entropy violation with a bound on
    each individual coordinate, even for unbounded tuple multiplicities. -/
theorem gap_bounded (counter : F.right d < F.left d) :
    ∃ (s : Sample) (x : I → s.Var), (∀ i, H (x i) ≤ log (Fintype.card D : ℝ)) ∧
      0 < log (F.left d : ℝ) - log (F.right d : ℝ) ∧
      log (F.left d : ℝ) - log (F.right d : ℝ) ≤ evalList x F.neg - evalList x F.pos := by
  obtain ⟨p,s,y,b⟩ := F.gap d (Nat.zero_le _ |>.trans_lt counter)
  have gt : log (F.right d : ℝ) < log (F.left d : ℝ) :=
    log_lt_log (by exact_mod_cast p) (by exact_mod_cast counter)
  exact ⟨s,Forward.coords y,fun i => s.log_alphabet (fun j => y j i),sub_pos.mpr gt,b⟩

theorem sound (h : F.Entropic) : F.Bag := by
  intro D fin d
  by_contra! bad
  obtain ⟨s,x,_,pos,b⟩ := F.gap_bounded d bad
  exact not_lt_of_ge (h s x) (sub_pos.mp (pos.trans_le b))

#print axioms gap
#print axioms gap_bounded
#print axioms sound
end
end Bag.Form
