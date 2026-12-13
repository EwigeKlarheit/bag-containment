import Bag.EffectivePaint

/- Girth uses all closed walks without immediate reversal, a stronger
   quantifier than testing just simple cycles. -/
namespace Bag.Raw.Corridor
noncomputable section
variable {V : Type} {n : ℕ} {s : V → Shade n} {b : Edges V}

def directed (b : Edges V) (x y : V) :=
  ∃ a ∈ b, a.args false = x ∧ a.args true = y

def adjacent (b : Edges V) (x y : V) :=
  ∃ a ∈ b, ∃ i : Bool, a.args i = x ∧ a.args (!i) = y

def GirthAbove (b : Edges V) (g : ℕ) : Prop :=
  ∀ k, 0 < k → ∀ f : ℕ → V,
    (∀ i, adjacent b (f (i%k)) (f ((i+1)%k))) →
    (∀ i, f (i%k) ≠ f ((i+2)%k)) → g < k

theorem reverse {x y : V} (h : adjacent b x y) : adjacent b y x := by
  obtain ⟨u,hu,i,rfl,rfl⟩ := h
  exact ⟨u,hu,!i,rfl,by simp⟩

namespace Painted
variable (h : Painted s b)
include h

theorem up {x y : V} (e : directed b x y) :
    (s y).l = (s x).l + 1 ∧
    ((s y).r = (s x).r + 1 ∨ (s x).r = (s y).r + 1) := by
  obtain ⟨a,ha,rfl,rfl⟩ := e
  have z := h.stride a ha false
  simp only [Bool.not_false] at z
  exact ⟨h.orient _ ha,by omega⟩

theorem asymmetric {x y : V} (e : directed b x y) : ¬ directed b y x := by
  intro f
  have := (h.up e).1
  have := (h.up f).1
  omega

theorem no_three {x y z w : V} (a : directed b x y) (c : directed b y z) :
    ¬ directed b z w := by
  intro d
  have p := h.up a
  have q := h.up c
  have r := h.up d
  have u := (s w).height
  by_cases k : (s x).l = 0
  · have v := (s x).first k
    have t := (s w).low (by omega)
    omega
  · have v := (s w).last (by omega)
    have t := (s x).high (by omega)
    omega

theorem close {x y : V} (e : adjacent b x y) :
    (s y).r = (s x).r + 1 ∨ (s x).r = (s y).r + 1 := by
  obtain ⟨a,ha,i,rfl,rfl⟩ := e
  exact (h.stride _ ha i).imp Eq.symm Eq.symm

theorem turn {x y z : V} (a : adjacent b y x) (c : adjacent b y z)
    (ne : x ≠ z) (e : (s x).r = (s z).r) : End (s y) := by
  obtain ⟨i,hi,u,rfl,rfl⟩ := a
  obtain ⟨j,hj,v,hv,rfl⟩ := c
  by_contra en
  exact ne (h.localize _ hi _ hj u v hv.symm en e)

theorem girth : GirthAbove b (n+2) := by
  intro k hk f adj nr
  let x := fun i : ℕ => f (i%k)
  let r := fun i : ℕ => (s (x i)).r
  have period (i : ℕ) : r (i+k) = r i := by simp [r,x]
  have nd (i : ℕ) : r (i+1) = r i + 1 ∨ r i = r (i+1) + 1 := h.close (adj i)
  have turn' (i : ℕ) (t : r i = r (i+2)) :
      r (i+1) = 0 ∨ r (i+1) = n+2 :=
    h.turn (reverse (adj i)) (adj (i+1)) (nr i) t
  have rn : (Finset.range k).Nonempty := ⟨0,Finset.mem_range.mpr hk⟩
  obtain ⟨i,hi,mi⟩ := Finset.exists_min_image (Finset.range k) r rn
  obtain ⟨j,hj,ma⟩ := Finset.exists_max_image (Finset.range k) r rn
  have lo (l : ℕ) : r i ≤ r l := by
    specialize mi (l%k) (Finset.mem_range.mpr (Nat.mod_lt l hk))
    simpa [r,x] using mi
  have up' (l : ℕ) : r l ≤ r j := by
    specialize ma (l%k) (Finset.mem_range.mpr (Nat.mod_lt l hk))
    simpa [r,x] using ma
  have extremum (u : ℕ) (e : (∀ l, r u ≤ r l) ∨ (∀ l, r l ≤ r u)) :
      r u = 0 ∨ r u = n+2 := by
    let l := u+k-1
    have fwd := nd l
    have bwd := nd (l+1)
    rw [show l+1+1=l+2 by omega] at bwd
    have p : r (l+1) = r u := by rw [show l+1=u+k by unfold l; omega,period]
    have q : r l = r (l+2) := by
      rcases e with t|t <;> have a := t l <;> have c := t (l+2) <;> omega
    rw [← p]
    exact turn' l q
  have a := extremum i (.inl lo)
  have c := extremum j (.inr up')
  have e := nd i
  have fi := lo (i+1)
  have fj := up' (i+1)
  have dist (p q : ℕ) : r (p+q) ≤ r p + q ∧ r p ≤ r (p+q)+q := by
    induction q with
    | zero => simp
    | succ q ih =>
      have := nd (p+q)
      rw [← Nat.add_assoc]
      omega
  have le := Finset.mem_range.mp hi
  have le' := Finset.mem_range.mp hj
  rcases le_total i j with z|z
  · have d := dist i (j-i)
    rw [Nat.add_sub_of_le z] at d
    omega
  · have d := dist j (i-j)
    rw [Nat.add_sub_of_le z] at d
    omega

end Painted
#print axioms Painted.asymmetric
#print axioms Painted.no_three
#print axioms Painted.girth
end
end Bag.Raw.Corridor
