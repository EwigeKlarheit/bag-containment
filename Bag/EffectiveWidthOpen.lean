import Bag.EffectiveWidthPath

namespace Bag.Raw.Width
open scoped Classical
open Finset
noncomputable section
variable {V W R I : Type} {a : R → Type} {k d : ℕ}

/-- All interface vertices are free and assumed to stay present.
    The cost is the maximum number of private vertices per time. -/
def Free (s : Finset W) : V ⊕ W → Prop := Sum.elim (fun _ => True) (· ∈ s)

def Fits (u : Atom a (V ⊕ W)) (s : Finset W) : Prop := ∀ j, Free s (u.args j)

def OpenPath (q : Open a V) (k : ℕ) : Prop :=
  ∃ B : ℕ → Finset q.Y, (∀ i, (B i).card ≤ k) ∧ (∀ v, ∃ i, v ∈ B i) ∧
    (∀ i j t, i ≤ j → j ≤ t → ∀ v, v ∈ B i → v ∈ B t → v ∈ B j) ∧
    ∀ u ∈ q.body, ∃ n, Fits u (B n)

namespace OpenPath
variable {q p : Open a V}

theorem mono (h : OpenPath q k) (le : k ≤ d) : OpenPath q d := by
  obtain ⟨B,w,r⟩ := h
  exact ⟨B,fun i => (w i).trans le,r⟩

theorem unit : OpenPath (Open.unit a V) k :=
  ⟨fun _ => ∅,by simp,fun v => Empty.elim v,fun _ _ _ _ _ v => Empty.elim v,
    fun _ h => by cases h⟩

theorem join (h : OpenPath q k) (g : OpenPath p k) : OpenPath (q.join p) k := by
  obtain ⟨B,w,all,span,cover⟩ := h
  obtain ⟨D,w',all',span',cover'⟩ := g
  choose vt hv using all
  choose et he using fun i => cover _ (q.body.get_mem i)
  let N := univ.sup vt + univ.sup et
  let E : ℕ → Finset (q.Y ⊕ p.Y) := fun i =>
    if i ≤ N then (B i).disjSum ∅ else (∅ : Finset q.Y).disjSum (D (i-(N+1)))
  have left (i) (v) : Sum.inl v ∈ E i ↔ i ≤ N ∧ v ∈ B i := by
    unfold E
    split <;> simp_all only [inl_mem_disjSum,notMem_empty,true_and,false_and]
  have right (i) (v) : Sum.inr v ∈ E i ↔ N < i ∧ v ∈ D (i-(N+1)) := by
    by_cases hi : i ≤ N
    · simp [E,hi,Nat.not_lt_of_ge hi]
    · simp [E,hi,Nat.lt_of_not_ge hi]
  refine ⟨E,?_,?_,?_,?_⟩
  · intro i
    change (E i).card ≤ k
    unfold E
    split <;> simp only [card_disjSum,card_empty,Nat.add_zero,Nat.zero_add]
    · exact w _
    · exact w' _
  · rintro (v|v)
    · exact ⟨vt v,(left _ _).mpr ⟨(le_sup (f:=vt) (mem_univ v)).trans (Nat.le_add_right _ _),hv v⟩⟩
    · obtain ⟨i,hi⟩ := all' v
      exact ⟨N+1+i,(right _ _).mpr ⟨by omega,by simpa using hi⟩⟩
  · rintro i j t a b (v|v) hi ht
    · obtain ⟨_,hi⟩ := (left _ _).mp hi
      obtain ⟨ct,ht⟩ := (left _ _).mp ht
      exact (left _ _).mpr ⟨b.trans ct,span _ _ _ a b _ hi ht⟩
    · obtain ⟨ci,hi⟩ := (right _ _).mp hi
      obtain ⟨_,ht⟩ := (right _ _).mp ht
      exact (right _ _).mpr ⟨ci.trans_le a,span' _ _ _ (Nat.sub_le_sub_right a _)
        (Nat.sub_le_sub_right b _) _ hi ht⟩
  · intro u hu
    rcases List.mem_append.mp hu with h|h
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hv
      have hi : et i ≤ N := (le_sup (f:=et) (mem_univ i)).trans (Nat.le_add_left _ _)
      refine ⟨et i,?_⟩
      intro j
      have hj := he i j
      change Free (E (et i)) (Sum.map id Sum.inl ((q.body.get i).args j))
      cases e : (q.body.get i).args j with
      | inl => trivial
      | inr y =>
        rw [e] at hj
        exact (left _ _).mpr ⟨hi,hj⟩
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      obtain ⟨i,hi⟩ := cover' v hv
      refine ⟨N+1+i,?_⟩
      intro j
      have hj := hi j
      change Free (E (N+1+i)) (Sum.map id Sum.inr (v.args j))
      cases e : v.args j with
      | inl => trivial
      | inr y =>
        rw [e] at hj
        exact (right _ _).mpr ⟨by omega,by rw [Nat.add_sub_cancel_left]; exact hj⟩

theorem power (h : OpenPath q k) (n : ℕ) : OpenPath (q.power n) k := by
  induction n with
  | zero => exact unit
  | succ n ih => exact h.join ih

theorem each (f : I → Open a V) (l : List I) (h : ∀ i, OpenPath (f i) k) :
    OpenPath (Open.each f l) k := by
  induction l with
  | nil => exact unit
  | cons i l ih => exact (h i).join ih

theorem close [Fintype V] (h : OpenPath q k) (le : Fintype.card V + k ≤ d+1) :
    Path q.close.body d := by
  obtain ⟨B,w,all,span,cover⟩ := h
  refine ⟨fun i => univ.disjSum (B i),?_,?_,?_,?_⟩
  · intro i
    change ((univ : Finset V).disjSum (B i)).card ≤ d+1
    rw [card_disjSum,card_univ]
    exact (Nat.add_le_add_left (w i) _).trans le
  · rintro (v|v)
    · exact ⟨0,inl_mem_disjSum.mpr (mem_univ _)⟩
    · obtain ⟨i,hi⟩ := all v
      exact ⟨i,inr_mem_disjSum.mpr hi⟩
  · rintro i j t a b (v|v) hi ht
    · exact inl_mem_disjSum.mpr (mem_univ _)
    · exact inr_mem_disjSum.mpr (span i j t a b v (inr_mem_disjSum.mp hi) (inr_mem_disjSum.mp ht))
  · intro u hu
    obtain ⟨i,hi⟩ := cover u hu
    refine ⟨i,?_⟩
    intro j
    have hj := hi j
    cases e : u.args j with
    | inl => exact inl_mem_disjSum.mpr (mem_univ _)
    | inr =>
      rw [e] at hj
      exact inr_mem_disjSum.mpr hj

#print axioms join
#print axioms close
end OpenPath
end
end Bag.Raw.Width
