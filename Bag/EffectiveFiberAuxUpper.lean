import Bag.EffectiveMeshTargets
import Bag.EffectiveFiberAuxTable

/- The peak factors cancel against the canonical rows. The remaining
   loss counts only syntactic choices; in particular it does not depend
   on the domain, support size, or the multiplicity base. -/
namespace Bag.Effective.Mesh.Grid.Aux
open Finset
open scoped Classical
noncomputable section

private theorem collect_power (n c k p q u : ℕ) (h : n ≤ c) :
    2 * p ^ n * q * (k * p) ^ (c-n) * u =
      p ^ c * (2 * k ^ (c-n) * u * q) := by
  have eq : p ^ n * p ^ (c-n) = p ^ c := by rw [← pow_add,Nat.add_sub_of_le h]
  rw [mul_pow,← eq]
  ring

private theorem collect_list {Y : Type} (l : List Y) (c : ℕ) (a p k q : Y → ℕ)
    (h : ∀ i ∈ l, a i ≤ p i ^ c * (k i * q i)) :
    (l.map a).prod ≤ (l.map p).prod ^ c * ((l.map k).prod * (l.map q).prod) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,mul_pow]
    exact (Nat.mul_le_mul (h i (List.mem_cons_self ..))
      (ih fun j hj => h j (List.mem_cons_of_mem i hj))).trans_eq (by ring)

variable {I W D : Type} (b : Plan I W) (π : W → Finset I) (d : Form.DB I D)
    [Fintype W]

def posLoss (l : List I) :=
  2 * Fintype.card W ^ (b.copies-1) * ((Fintype.card W ^ 2) ^ l.length) ^ b.copies

def negLoss (l : List I) :=
  2 * Fintype.card W ^ (b.copies-2) * ((Fintype.card W ^ 3) ^ l.length) ^ b.copies

def loss := (Fintype.card W ^ b.names.seq.length) ^ b.copies *
  (b.pos.map (posLoss b)).prod * (b.neg.map (negLoss b)).prod

variable [Fintype I] [Fintype D]

abbrev mainTable := table b π d (Pvalue b π d) (Nvalue b π d)

theorem plus_le (h : Views b π) (hd : d.IsSet)
    (r : I → D) (hr : ∀ S, d.B S (Form.restrict S r) = 1) (l : List I) (hl : l ∈ b.pos) :
    plus b (mainTable b π d) (enc π r) l ≤
      peak b (A π d) l ^ b.copies * (posLoss b l * d.size l.toFinset) := by
  let w := b.node l
  have sz : 0 < d.size (π w) := by
    have pick := single_le_sum (f := d.B (π w)) (fun _ _ => Nat.zero_le _)
      (mem_univ (Form.restrict (π w) r))
    rw [hr] at pick
    exact pick
  have leaf_sum : ∑ z, M π (enc π r) z * Pvalue b π d l z ≤
      Fintype.card W * peak b (A π d) l := by
    rw [sum_aux_eq]
    exact (sum_le_sum (s := univ) (fun w _ => P_le b π d hd l (atCell π r w))).trans_eq
      (by rw [sum_const,card_univ,smul_eq_mul])
  have ps := Psize b π d l sz
  rw [h.pos l hl] at ps
  rw [plus]
  refine (Nat.mul_le_mul (Nat.mul_le_mul ps (Nat.pow_le_pow_left leaf_sum _))
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left (pull_le π r) _) _)).trans_eq ?_
  simpa only [pow_one,posLoss] using collect_power 1 b.copies (Fintype.card W)
    (peak b (A π d) l) (d.size l.toFinset) (((Fintype.card W ^ 2) ^ l.length) ^ b.copies) b.one

theorem minus_le (h : Views b π) (hd : d.IsSet)
    (r : I → D) (hr : d.A r = 1) (l : List I) (hl : l ∈ b.neg) :
    minus b (mainTable b π d) (enc π r) l ≤
      peak b (A π d) l ^ b.copies * (negLoss b l * d.degree l.toFinset r) := by
  let S := π (b.node l)
  have sz : 0 < d.degree S r := by
    have pick := single_le_sum
      (f := fun t => if Form.restrict S t = Form.restrict S r then d.A t else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ r)
    simp only [if_true,hr] at pick
    exact pick
  have ns := Ndeg b π d l r hr sz
  rw [h.neg l hl l List.suffix_rfl] at ns
  have push_sum : (∑ z : X π D, B b π z) * push (mainTable b π d) (enc π r) ^ l.length ≤
      (Fintype.card W ^ 3) ^ l.length :=
    (Nat.mul_le_mul (sum_B (D := D) b π h) (Nat.pow_le_pow_left (push_le π r) _)).trans_eq (one_mul _)
  rw [minus]
  refine (Nat.mul_le_mul (Nat.mul_le_mul ns (Nat.pow_le_pow_left (Nsize b π d hd l r) _))
      (Nat.pow_le_pow_left push_sum _)).trans_eq ?_
  exact collect_power 2 b.copies (Fintype.card W) (peak b (A π d) l)
    (d.degree l.toFinset r) (((Fintype.card W ^ 3) ^ l.length) ^ b.copies) (b.two hl)

theorem roots_le (h : Views b π) (hd : d.IsSet)
    (proj : ∀ r, d.A r = 1 → ∀ S, d.B S (Form.restrict S r) = 1) (r : I → D) :
    roots b (mainTable b π d) (enc π r) ≤
      ((b.pos.map (peak b (A π d))).prod * (b.neg.map (peak b (A π d))).prod) ^ b.copies *
      (loss b * (b.form.weight d r ^ b.form.copies *
        (b.form.neg.map (fun S => d.degree S r)).prod * (b.form.pos.map d.size).prod)) := by
  by_cases a : d.A r = 0
  · simp only [roots,mainTable,table,live_enc,a,zero_pow (Nat.ne_of_gt b.one),zero_mul,Nat.zero_le]
  have one : d.A r = 1 := le_antisymm (hd.1 _) (Nat.one_le_iff_ne_zero.mpr a)
  have weight : b.form.weight d r = 1 := by
    rw [Form.weight,one,one_mul]
    apply List.prod_eq_one
    intro n hn
    obtain ⟨S,_,rfl⟩ := List.mem_map.mp hn
    exact proj r one S
  have pl := collect_list b.pos b.copies (plus b (mainTable b π d) (enc π r))
    (peak b (A π d)) (posLoss b) (fun l => d.size l.toFinset)
    (plus_le b π d h hd r (proj r one))
  have ml := collect_list b.neg b.copies (minus b (mainTable b π d) (enc π r))
    (peak b (A π d)) (negLoss b) (fun l => d.degree l.toFinset r)
    (minus_le b π d h hd r one)
  have root : (mainTable b π d).T (enc π r) = 1 := one
  rw [roots,root,weight,one_pow,one_pow,one_mul,one_mul]
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left
    (Nat.pow_le_pow_left (pick_le π r) _) _) pl) ml).trans_eq ?_
  simp only [loss,Plan.form,List.map_map,Function.comp_def,mul_pow]
  ring

theorem upper (h : Views b π) (hd : d.IsSet)
    (proj : ∀ r, d.A r = 1 → ∀ S, d.B S (Form.restrict S r) = 1) :
    right b (table b π d (Pvalue b π d) (Nvalue b π d)) ≤
      ((b.pos.map (peak b (A π d))).prod * (b.neg.map (peak b (A π d))).prod) ^ b.copies *
        (loss b * b.form.right d) := by
  have off (x : X π D) (hx : ∀ r, x ≠ enc π r) : roots b (mainTable b π d) x = 0 := by
    have zero : (mainTable b π d).T x = 0 := live_zero π d x hx
    rw [roots,zero,zero_pow (Nat.ne_of_gt b.one),zero_mul,zero_mul,zero_mul]
  rw [right,sum_enc π _ off, Form.right, sum_mul, mul_sum, mul_sum]
  exact sum_le_sum fun r _ => roots_le b π d h hd proj r

#print axioms plus_le
#print axioms minus_le
#print axioms roots_le
#print axioms upper
end
end Bag.Effective.Mesh.Grid.Aux
