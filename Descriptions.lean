import Bag.EffectiveSharpFinal

/- Supplement to Theorem 24. A description may use the input pair as side
information. We only need its effective decoder for the size of the output;
in particular no decidability of the decoded witness relation is needed. -/
namespace Bag.Effective.Description
open Flat Sharp Raw Raw.Corridor J
noncomputable section
variable {A : Type} [Fintype A] [Primcodable A]

def cap (k : ℕ) : ℕ → ℕ := Nat.rec 0 fun _ v => (Nat.pair k v).succ

theorem cap_prim (k : ℕ) : Primrec (cap k) := by
  exact Primrec.nat_rec' (h := fun (_ : ℕ) (p : ℕ × ℕ) => (Nat.pair k p.2).succ)
    Primrec.id (Primrec.const 0)
    (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const k) (Primrec.snd.comp Primrec.snd)))

theorem cap_bound (s : List A) (n : ℕ) (hs : s.length ≤ n) :
    Encodable.encode s ≤ cap (Finset.univ.sup (Encodable.encode : A → ℕ)) n := by
  let k := Finset.univ.sup (Encodable.encode : A → ℕ)
  induction n generalizing s with
  | zero =>
    have : s = [] := List.length_eq_zero_iff.mp (by omega)
    rw [this, Encodable.encode_list_nil]
    exact Nat.zero_le _
  | succ n ih =>
    cases s with
    | nil => rw [Encodable.encode_list_nil]; exact Nat.zero_le _
    | cons a s =>
      rw [Encodable.encode_list_cons]
      have h₁ : Encodable.encode a ≤ k := Finset.le_sup (Finset.mem_univ a)
      have h₂ : Encodable.encode s ≤ cap k n := ih s (Nat.le_of_succ_le_succ hs)
      apply Nat.succ_le_succ
      apply le_trans (b := Nat.pair k (Encodable.encode s))
      · exact (show StrictMono (fun a => Nat.pair a (Encodable.encode s)) from
          fun _ _ ha => Nat.pair_lt_pair_left _ ha).monotone h₁
      · exact (show StrictMono (Nat.pair k) from fun _ _ ha => Nat.pair_lt_pair_right _ ha).monotone h₂

def major (f : Pair × ℕ → ℕ) (x : Pair) : ℕ → ℕ :=
  Nat.rec (f (x,0)) fun i v => v + f (x,i+1)

theorem major_comp {f : Pair × ℕ → ℕ} (hf : Computable f)
    {n : Pair → ℕ} (hn : Computable n) : Computable fun x => major f x (n x) := by
  exact Computable.nat_rec (h := fun x p => p.2 + f (x,p.1 + 1))
    hn (hf.comp (Computable.id.pair (Computable.const 0)))
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.fst.pair (Computable.succ.comp (Computable.fst.comp Computable.snd)))))

theorem major_le (f : Pair × ℕ → ℕ) (x : Pair) {n i : ℕ} (h : i ≤ n) :
    f (x,i) ≤ major f x n := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ n ih =>
    change f (x,i) ≤ major f x n + f (x,n+1)
    rcases Nat.eq_or_lt_of_le h with e|e
    · rw [e]; exact Nat.le_add_left _ _
    · exact (ih (by omega)).trans (Nat.le_add_right _ _)

/-- An arbitrary effective finite description scheme, measuring the decoded
domain size. There is no requirement that the decoder halt on invalid inputs. -/
structure Scheme (A : Type) [Primcodable A] where
  legal : Pair × List A → Prop
  measure : Pair × List A → Part ℕ
  test : ComputablePred legal
  decode : Partrec measure
  halts : ∀ u, legal u → (measure u).Dom

def Scheme.Represents (d : Scheme A) (w : Pair) (s : List A) (n : ℕ) :=
  d.legal (w,s) ∧ n ∈ d.measure (w,s)

omit [Fintype A] in
theorem extend (d : Scheme A) :
    ∃ f : Pair × List A → ℕ, Computable f ∧ ∀ w s n, d.Represents w s n → f (w,s) = n := by
  obtain ⟨c,hc,eq⟩ := ComputablePred.computable_iff.mp d.test
  let f := fun u => bif c u then d.measure u else Part.some 0
  have hf : Partrec f := Partrec.cond hc d.decode (Computable.const 0).partrec
  have ok (u) : (f u).Dom := by
    unfold f
    cases e : c u with
    | false => exact trivial
    | true => exact d.halts u (by rw [eq]; exact e)
  refine ⟨fun u => (f u).get (ok u),hf.of_eq_tot (fun u => Part.get_mem _),?_⟩
  rintro w s n ⟨h,e⟩
  apply Part.get_eq_of_mem _ (ok _)
  rw [eq] at h
  change c (w,s) = true at h
  simpa [f,h] using e

theorem bound (d : Scheme A) (b : Pair → ℕ) (hb : Computable b) :
    ∃ f : Pair → ℕ, Computable f ∧ ∀ w s n, d.Represents w s n → s.length ≤ b w → n ≤ f w := by
  obtain ⟨g,hg,eq⟩ := extend d
  let r : Pair × ℕ → ℕ := fun p => g (p.1, (Encodable.decode (α := List A) p.2).getD [])
  have hr : Computable r := hg.comp (Computable.fst.pair
    ((Computable.decode.comp Computable.snd).option_getD (Computable.const [])))
  let k := Finset.univ.sup (Encodable.encode : A → ℕ)
  refine ⟨_, major_comp hr ((cap_prim k).to_comp.comp hb), ?_⟩
  intro w s n valid len
  have h := major_le r w (cap_bound s _ len)
  simpa [r,Encodable.encodek,eq w s n valid] using h

/-- For either database convention, no winning domain size can even be *named*
by a legal string within the proposed budget. Thus every description of a
winning instance is longer, whenever the system describes one. -/
def Hard (C : Pair → Prop) (d : Scheme A) :=
  ∀ b : Pair → ℕ, Computable b → ∃ w, C w ∧ (∀ u, ¬Included u w) ∧
    ∀ (u : Bool) (t : Trial), count u w.1 w.2.2 t < count u w.1 w.2.1 t →
      ∀ s, d.Represents w s t.1 → b w < s.length

def HardGraph (C : Pair → Prop) (d : Scheme A) :=
  ∀ b : Pair → ℕ, Computable b → ∃ w, C w ∧ ¬Compared w ∧
    ∃ (q p : CQ binary) (l : Bright q) (r : Bright p), Flat.Real q p w ∧
      ∀ (D : Type) [Fintype D] (g : Graph D), homs (frame p r) g < homs (frame q l) g →
        ∀ s, d.Represents w s (Fintype.card D) → b w < s.length

theorem short {R : Type} {a : R → Type} [Fintype R] [∀ r, Fintype (a r)]
    {z : Schema a} {C : Pair → Prop} (h : NoSmall z C) (d : Scheme A) :
    Hard C d := by
  intro b hb
  obtain ⟨f,hf,upper⟩ := bound d b hb
  obtain ⟨w,good,bad,lower⟩ := h _ hf
  exact ⟨w,good,bad,fun u t e s r => lt_of_not_ge fun hs =>
    (not_le.mpr (lower u t e).1) (upper w s _ r hs)⟩

theorem short_graph {C : Pair → Prop} (h : NoSmallGraph C) (d : Scheme A) :
    HardGraph C d := by
  intro b hb
  obtain ⟨f,hf,upper⟩ := bound d b hb
  obtain ⟨w,good,bad,q,p,l,r,real,lower⟩ := h _ hf
  refine ⟨w,good,bad,q,p,l,r,real,?_⟩
  intro D _ g e s rep
  exact lt_of_not_ge fun hs => (not_le.mpr (lower D g e).1) (upper w s _ rep hs)

theorem ternary_descriptions : ∃ K, ∀ (A : Type) [Fintype A] [Primcodable A] (d : Scheme A),
    Hard (Within Tri K) d := by
  obtain ⟨K,_,h⟩ := ternary_23_24
  exact ⟨K,fun _ _ _ d => short h d⟩

theorem directed_descriptions (g : ℕ) :
    ∃ K, ∀ (A : Type) [Fintype A] [Primcodable A] (d : Scheme A), Hard (Within (Arrow g) K) d := by
  obtain ⟨K,_,h⟩ := directed_23_24 g
  exact ⟨K,fun _ _ _ d => short h d⟩

theorem undirected_descriptions :
    ∃ K, ∀ (A : Type) [Fintype A] [Primcodable A] (d : Scheme A), HardGraph (Within Simple K) d := by
  obtain ⟨K,_,h⟩ := undirected_23_24
  exact ⟨K,fun _ _ _ d => short_graph h d⟩

#print Scheme.Represents
#print Hard
#print HardGraph
#check ternary_descriptions
#check directed_descriptions
#check undirected_descriptions
#print axioms ternary_descriptions
#print axioms directed_descriptions
#print axioms undirected_descriptions
end
end Bag.Effective.Description

