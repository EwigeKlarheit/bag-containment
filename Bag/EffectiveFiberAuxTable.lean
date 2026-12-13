import Bag.EffectiveFiberAux

/- Canonical rows furnish a lower bound, without assuming that arbitrary
   assignments satisfy any of the intended projection dependencies. -/
namespace Bag.Effective.Mesh.Grid.Aux
open Finset
open scoped Classical
noncomputable section

variable {I W D : Type} (b : Plan I W) (π : W → Finset I) (d : Form.DB I D)
    (P : List I → X π D → ℕ) (N : List I → X π D → X π D → ℕ)

def live : X π D → ℕ
  | .inr (.inl r) => d.A r
  | _ => 0

theorem live_enc (r : I → D) : live π d (enc π r) = d.A r := rfl

theorem live_zero (z : X π D) (h : ∀ r, z ≠ enc π r) : live π d z = 0 := by
  rcases z with _|r|_
  · rfl
  · exact (h r rfl).elim
  · rfl

theorem live_le (hd : d.IsSet) (z : X π D) : live π d z ≤ 1 := by
  rcases z with _|r|_
  · exact Nat.zero_le _
  · exact hd.1 r
  · exact Nat.zero_le _

def table : Mesh.DB I (X π D) where
  T := live π d
  M := M π
  B := B b π
  G := G π
  K := K π
  L := L π
  P := P
  N := N

def canonical (r : I → D) : Assign W (X π D) := (enc π r, atCell π r)

theorem canonical_inj : Function.Injective (canonical (D := D) π) := by
  intro r s h
  exact enc_inj π (congrArg Prod.fst h)

theorem leaf_eq (h : Views b π) (r : I → D) (l : List I) (mem : l ∈ b.pos) :
    leaf b (table b π d P N) (canonical π r) l = P l (atCell π r (b.node l)) := by
  have g : (l.map (fun i => G π (atCell π r (b.node l)) (atCell π r (b.atom i)))).prod = 1 := by
    apply List.prod_eq_one
    intro q m
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
    apply G_eq
    rw [h.atom,h.pos l mem,singleton_subset_iff,List.mem_toFinset]
    exact hi
  simp only [leaf,table,canonical,g,mul_one]

theorem tree_eq (h : Views b π) (r : I → D) (l : List I) (mem : l ∈ b.neg) :
    tree b (table b π d P N) (canonical π r) l = 1 := by
  suffices ∀ z, z <:+ l → tree b (table b π d P N) (canonical π r) z = 1 from
    this l List.suffix_rfl
  intro z
  induction z with
  | nil => intro _; rw [tree]; exact B_eq b π r
  | cons i z ih =>
    intro hz
    have hz' := (List.suffix_cons i z).trans hz
    have sub : π (b.node (i :: z)) ⊆ π (b.node z) ∪ π (b.atom i) := by
      rw [h.neg l mem _ hz,h.neg l mem _ hz',h.atom,List.toFinset_cons,insert_eq,union_comm]
    rw [tree,ih hz']
    simp only [table,canonical,K_eq,L_eq π r _ _ _ sub,mul_one]

theorem twig_eq (h : Views b π) (r : I → D) (l : List I) (mem : l ∈ b.neg) :
    twig b (table b π d P N) (canonical π r) l = N l (enc π r) (atCell π r (b.node l)) := by
  rw [twig,tree_eq b π d P N h r l mem,mul_one]; rfl

variable (h : Views b π) (hd : d.IsSet) (f : List I → ℕ)
    (hp : ∀ l r, P l (atCell π r (b.node l)) =
      f l * d.B (π (b.node l)) (Form.restrict (π (b.node l)) r))
    (hn : ∀ l r, N l (enc π r) (atCell π r (b.node l)) = f l * d.A r)

include h hd hp hn in
theorem row_eq (r : I → D) :
    row b (table b π d P N) (canonical π r) =
      (b.pos.map f).prod * (b.neg.map f).prod * b.form.weight d r := by
  let g (l : List I) := d.B l.toFinset (Form.restrict l.toFinset r)
  have m : (b.names.seq.map (fun w => M π (enc π r) (atCell π r w))).prod = 1 := by
    simp only [M_eq,List.prod_map_one]
  have left_eq : (b.pos.map (leaf b (table b π d P N) (canonical π r))).prod =
      (b.pos.map f).prod * (b.pos.map g).prod := by
    rw [← List.prod_map_mul]
    apply congrArg List.prod
    apply List.map_congr_left
    intro l hl
    rw [leaf_eq b π d P N h r l hl,hp,h.pos l hl]
  rw [row,left_eq]
  change d.A r * (b.names.seq.map (fun w => M π (enc π r) (atCell π r w))).prod *
      ((b.pos.map f).prod * (b.pos.map g).prod) *
      (b.neg.map (twig b (table b π d P N) (canonical π r))).prod = _
  have e : b.form.weight d r = d.A r * (b.pos.map g).prod := by
    simp only [Form.weight,Plan.form,List.map_map,Function.comp_def,g]
  rw [e,m]
  by_cases a : d.A r = 0
  · simp [a]
  have one : d.A r = 1 := le_antisymm (hd.1 r) (Nat.one_le_iff_ne_zero.mpr a)
  have right_eq : b.neg.map (twig b (table b π d P N) (canonical π r)) = b.neg.map f := by
    apply List.map_congr_left
    intro l hl
    rw [twig_eq b π d P N h r l hl,hn,one,mul_one]
  rw [right_eq]
  ring

variable [Fintype W] [Fintype I] [Fintype D]

theorem sum_enc (g : X π D → ℕ) (z : ∀ x, (∀ r, x ≠ enc π r) → g x = 0) :
    ∑ x, g x = ∑ r, g (enc π r) := by
  rw [← sum_subset (subset_univ (univ.image (enc (D := D) π))) (fun x _ hx =>
    z x (fun r e => hx (mem_image.mpr ⟨r,mem_univ _,e.symm⟩))),sum_image (enc_inj π).injOn]

include h hd hp hn in
theorem lower :
    ((b.pos.map f).prod * (b.neg.map f).prod) ^ b.copies * b.form.left d ≤
      left b (table b π d P N) := by
  have copies : b.form.copies = b.copies := by simp [Plan.form,Form.copies,Plan.copies]
  rw [Form.left,copies,← mul_pow,left]
  apply Nat.pow_le_pow_left
  let R := row b (table b π d P N)
  calc
    _ = ∑ r, R (canonical π r) := by
      rw [mul_sum]
      exact sum_congr rfl fun r _ => (row_eq b π d P N h hd f hp hn r).symm
    _ = ∑ u ∈ univ.image (canonical (D := D) π), R u :=
      (sum_image (canonical_inj π).injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

#print axioms live_enc
#print axioms live_zero
#print axioms live_le
#print axioms canonical_inj
#print axioms leaf_eq
#print axioms tree_eq
#print axioms twig_eq
#print axioms row_eq
#print axioms sum_enc
#print axioms lower
end
end Bag.Effective.Mesh.Grid.Aux
