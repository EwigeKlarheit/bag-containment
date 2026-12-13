import Bag.EffectiveFiberPlus

namespace Bag.Effective.Mesh
open Finset Real Sample
open scoped Classical
noncomputable section

variable {I W D : Type} (b : Plan I W) (d : DB I D) {s : Sample} (y : s.Ω → Assign W D)

def nodes (l : List I) := s.obs (fun j => (y j).2 (b.node l))

/-- To recover a node from all of its atoms, recover the tail node
    first, then use the head coordinate and the tail node. -/
theorem tree_step (u v a A : s.Var) :
    C v (a ⊔ A) ≤ C v (u ⊔ a) + C u A := by
  rw [add_comm]
  exact (c_via v u (a ⊔ A)).trans (add_le_add
    (c_ant le_sup_right)
    (c_ant (sup_le_sup_left le_sup_left _)))

variable [Fintype D]

theorem tree_bound (l : List I)
    (ht : ∀ j, 0 < tree b d (y j) l) :
    (∀ j, 0 < (∑ x, d.B x) * push d (y j).1 ^ l.length) ∧
    C (nodes b y l) (l.toFinset.sup (atoms b y)) + s.logMean (fun j => tree b d (y j) l) ≤
      s.logMean (fun j => (∑ x, d.B x) * push d (y j).1 ^ l.length) := by
  induction l with
  | nil =>
    have hp (j) : 0 < d.B ((y j).2 (b.node [])) := by simpa only [tree] using ht j
    let f := fun j => (y j).2 (b.node [])
    simp only [tree, List.length_nil, pow_zero, mul_one, List.toFinset_nil, sup_empty, c_bot,
      logMean_const]
    exact ⟨fun _ => (s.log_total f d.B hp).1, s.weight_bound f d.B hp⟩
  | cons i l ih =>
    let r (j : s.Ω) := (y j).1
    let a (j : s.Ω) := (y j).2 (b.node l)
    let v (j : s.Ω) := (y j).2 (b.atom i)
    let z (j : s.Ω) := (y j).2 (b.node (i::l))
    let k (j) := d.K (r j) (a j) (v j)
    let u (j) := d.L (a j) (v j) (z j)
    let T (j : s.Ω) := tree b d (y j) l
    let F (j) := push d (r j)
    let G (j) := (∑ x, d.B x) * F j ^ l.length
    have hprod (j) : 0 < (k j * u j) * T j := by simpa only [tree] using ht j
    have hku (j) := Nat.pos_of_mul_pos_right (hprod j)
    have hk (j) := Nat.pos_of_mul_pos_right (hku j)
    have hu (j) := Nat.pos_of_mul_pos_left (hku j)
    have hT (j) := Nat.pos_of_mul_pos_left (hprod j)
    obtain ⟨hG, bound⟩ := ih hT
    have hF (j) : 0 < F j := by
      let R (x y : D) := d.K (r j) x y * ∑ z, d.L x y z
      have p := (hu j).trans_le (single_le_sum (f := d.L (a j) (v j))
        (fun _ _ => Nat.zero_le _) (mem_univ (z j)))
      have q := (Nat.mul_pos (hk j) p).trans_le (single_le_sum (f := R (a j))
        (fun _ _ => Nat.zero_le _) (mem_univ (v j)))
      exact q.trans_le (single_le_sum (f := fun x => ∑ y, R x y)
        (fun _ _ => Nat.zero_le _) (mem_univ (a j)))
    have eq (j) : (∑ x, d.B x) * push d (y j).1 ^ (i::l).length = F j * G j := by
      rw [List.length_cons, pow_succ', mul_left_comm]
    refine ⟨fun j => by rw [eq]; exact Nat.mul_pos (hF j) (hG j), ?_⟩
    simp only [List.toFinset_cons, sup_insert, eq, tree]
    change C (s.obs z) (s.obs v ⊔ l.toFinset.sup (atoms b y)) +
      s.logMean (fun j => k j * u j * T j) ≤ s.logMean (fun j => F j * G j)
    rw [s.logMean_mul _ _ hku hT, s.logMean_mul k u hk hu, s.logMean_mul F G hF hG]
    have step : C (s.obs z) (s.obs a ⊔ s.obs v) + (s.logMean k + s.logMean u) ≤
        s.logMean F := by
      rw [C, sup_comm, ← add_assoc]
      exact s.fiber_KL r a v z d.K d.L hk hu
    exact (add_le_add_left (tree_step (s.obs a) _ _ _) _).trans
      ((add_add_add_comm ..).le.trans (add_le_add step bound))

/-- Negative branch: two copies pay for the two occurrences of N, and
    each other copy keeps the actually observed summand of N. -/
theorem minus_bound (l : List I) (mem : l ∈ b.neg)
    (hl : ∀ j, 0 < twig b d (y j) l) :
    (∀ j, 0 < minus b d (y j).1 l) ∧
    H (s.obs (fun j => (y j).1)) - H (l.toFinset.sup (atoms b y)) +
      (b.copies : ℝ) * s.logMean (fun j => twig b d (y j) l) ≤
      s.logMean (fun j => minus b d (y j).1 l) := by
  let r (j : s.Ω) := (y j).1
  let z (j : s.Ω) := (y j).2 (b.node l)
  let A := l.toFinset.sup (atoms b y)
  let n (j) := d.N l (r j) (z j)
  let T (j : s.Ω) := tree b d (y j) l
  let U (j) := chain d (r j) l
  let V (j) := ∑ x, d.N l (r j) x
  let G (j) := (∑ x, d.B x) * push d (r j) ^ l.length
  have hn (j) : 0 < n j := Nat.pos_of_mul_pos_right (hl j)
  have ht (j) : 0 < T j := Nat.pos_of_mul_pos_left (hl j)
  have hu (j) : 0 < U j := by
    have hp := (hn j).trans_le (single_le_sum (f := fun x => d.N l x (z j))
      (fun _ _ => Nat.zero_le _) (mem_univ (r j)))
    exact (Nat.mul_pos (hn j) hp).trans_le (single_le_sum
      (f := fun x => d.N l (r j) x * ∑ u, d.N l u x) (fun _ _ => Nat.zero_le _) (mem_univ (z j)))
  have nv (j) : n j ≤ V j := single_le_sum (f := d.N l (r j))
    (fun _ _ => Nat.zero_le _) (mem_univ (z j))
  have hv (j) : 0 < V j := (hn j).trans_le (nv j)
  obtain ⟨hg, bound⟩ := tree_bound b d y l ht
  have left (j) : 0 < U j * V j ^ (b.copies - 2) := Nat.mul_pos (hu j) (pow_pos (hv j) _)
  refine ⟨fun j => Nat.mul_pos (left j) (pow_pos (hg j) _), ?_⟩
  change H (s.obs r) - H A + (b.copies : ℝ) * s.logMean (fun j => n j * T j) ≤
      s.logMean (fun j => U j * V j ^ (b.copies - 2) * G j ^ b.copies)
  rw [s.logMean_mul n T hn ht, s.logMean_mul _ _ left (fun j => pow_pos (hg j) _),
      s.logMean_mul U _ hu (fun j => pow_pos (hv j) _), logMean_pow, logMean_pow,
      Nat.cast_sub (b.two mem), Nat.cast_ofNat]
  have e : H (s.obs r) - H (s.obs z) + 2 * s.logMean n ≤ s.logMean U :=
    s.fiber_N r z (d.N l) hn
  have f : s.logMean n ≤ s.logMean V := s.logMean_mono hn nv
  change C (s.obs z) A + s.logMean T ≤ s.logMean G at bound
  have k : 2 ≤ (b.copies : ℝ) := by exact_mod_cast b.two mem
  have k' : 1 ≤ (b.copies : ℝ) := by exact_mod_cast b.one
  have le : H (s.obs z) ≤ C (s.obs z) A + H A := by
    rw [C,sub_add_cancel]; exact Info.mono le_sup_left
  linarith only [le, e, mul_le_mul_of_nonneg_left f (sub_nonneg.mpr k),
    mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg b.copies),
    le_mul_of_one_le_left (c0 (s.obs z) A) k']

#print axioms tree_step
#print axioms tree_bound
#print axioms minus_bound
end
end Bag.Effective.Mesh
