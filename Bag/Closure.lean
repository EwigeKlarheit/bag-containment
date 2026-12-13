import Bag.Profile
import Mathlib.Data.Nat.Pairing

namespace Bag
noncomputable section
open Finset

namespace RateModel

def schedule (n : ℕ) : Bundle × Bundle :=
  Classical.choose (exists_surjective_nat (Bundle × Bundle)) (Nat.unpair n).1

theorem appears (M Z : Bundle) (lo : ℕ) : ∃ n ≥ lo, schedule n = (M,Z) := by
  obtain ⟨i,hi⟩ := Classical.choose_spec (exists_surjective_nat (Bundle × Bundle)) (M,Z)
  exact ⟨Nat.pair i lo,Nat.right_le_pair _ _,by rw [schedule,Nat.unpair_pair]; exact hi⟩

def earlier (A : Bundle) (t : ℕ) := ∀ i ∈ A, i < t
def stage (A : Bundle) := A.sup id + 1
variable {A B T : Bundle} {m n N : ℕ}

theorem by_stage (A : Bundle) : earlier A (stage A) :=
  fun _ h => Nat.lt_succ_of_le (Finset.le_sup (f:=id) h)

theorem earlier.mono (h : earlier A n) (e : n ≤ m) : earlier A m :=
  fun i hi => (h i hi).trans_le e

theorem earlier.sub (h : earlier B n) (e : A ⊆ B) : earlier A n :=
  fun i hi => h i (e hi)

theorem earlier.combine (h : earlier A n) (k : earlier B n) : earlier (A ∪ B) n :=
  fun i hi => (mem_union.mp hi).elim (h i) (k i)

theorem earlier.ne (h : earlier A n) : n ∉ A := fun e => lt_irrefl _ (h _ e)

variable (d : RateModel) (N : ℕ)
def chain : ℕ → RateModel
  | 0 => d
  | n+1 => (chain n).grow (N+n) (schedule n).1 (schedule n).2

theorem settled (h : earlier A (N+n)) (e : n ≤ m) :
    (d.chain N m).h A = (d.chain N n).h A := by
  induction m,e using Nat.le_induction with
  | base => rfl
  | succ m le ih =>
    rw [chain,preserved _ _ _ _ (h.mono (by omega)).ne]
    exact ih

def stable (A : Bundle) := (d.chain N (stage A)).h A

theorem at_level (h : earlier A (N+n)) : d.stable N A = (d.chain N n).h A := by
  unfold stable
  rcases le_total n (stage A) with e|e
  · exact d.settled N h e
  exact (d.settled N ((by_stage A).mono (Nat.le_add_left ..)) e).symm

theorem recover (h : earlier A N) : d.stable N A = d.h A :=
  d.at_level N (n:=0) h

@[implicit_reducible] def closed : Info (Finset ℕ) where
  H := d.stable N
  zero := (d.recover N (A:=∅) (by simp [earlier])).trans d.h0
  mono {A B} sub := by
    have h : earlier B (N+stage B) := (by_stage B).mono (Nat.le_add_left ..)
    rw [d.at_level N h,d.at_level N (h.sub sub)]
    exact mono _ sub
  sub A B T := by
    let n := stage (A ∪ B ∪ T)
    have all : earlier (A ∪ B ∪ T) (N+n) := (by_stage _).mono (Nat.le_add_left ..)
    have left := all.sub (subset_union_left (s₁:=A∪B) (s₂:=T))
    have a : earlier A (N+n) := left.sub subset_union_left
    have b : earlier B (N+n) := left.sub subset_union_right
    have c : earlier T (N+n) := all.sub subset_union_right
    change d.stable N (A∪B∪T) + d.stable N T ≤ d.stable N (A∪T) + d.stable N (B∪T)
    rw [d.at_level N all,d.at_level N c,d.at_level N (a.combine c),d.at_level N (b.combine c)]
    exact sub _ _ _ _

def diff (A B : Bundle) := d.stable N (A∪B) - d.stable N B

theorem extracted {M Z : Bundle} (eq : schedule n = (M,Z))
    (hm : earlier M (N+n)) (hz : earlier Z (N+n)) (sub : A ⊆ M) :
    d.diff N {N+n} A = d.diff N Z A - d.diff N Z M := by
  have a := hm.sub sub
  have j : earlier {N+n} (N+(n+1)) := by
    intro i hi; rw [mem_singleton.mp hi]; omega
  have b := a.mono (show N+n ≤ N+(n+1) by omega)
  calc
    _ = (d.chain N (n+1)).cond {N+n} A := by
      unfold diff cond
      rw [d.at_level N (j.combine b),d.at_level N b]
    _ = (d.chain N n).cond Z A - (d.chain N n).cond Z M := by
      rw [chain,eq]
      exact created _ _ _ _ a.ne sub
    _ = _ := by
      unfold diff cond
      rw [d.at_level N (hz.combine a),d.at_level N a,d.at_level N (hz.combine hm),d.at_level N hm]

theorem extract : @Extract (Finset ℕ) _ _ (d.closed N) := by
  letI : Info (Finset ℕ) := d.closed N
  constructor
  intro A B Z
  obtain ⟨n,le,eq⟩ := appears (A∪B) Z (stage (A∪B∪Z))
  have all : earlier (A∪B∪Z) (N+n) := (by_stage _).mono (by omega)
  have m : earlier (A∪B) (N+n) := all.sub subset_union_left
  have z : earlier Z (N+n) := all.sub subset_union_right
  have identity (T : Bundle) (sub : T ⊆ A ∪ B) :
      C ({N+n}:Bundle) T = C Z T - C Z (A ⊔ B) := d.extracted N eq m z sub
  refine ⟨{N+n},?_,?_,?_⟩
  · have e := identity ∅ (empty_subset _)
    change C _ ⊥ = C _ ⊥ - _ at e
    rw [c_bot,c_bot,← i_eq,i_sym] at e
    exact e
  · rw [identity _ subset_union_left,j_sym,j_eq,sup_comm B A]
  · rw [identity _ subset_union_right,j_sym,j_eq]

#print axioms extract
end RateModel
end
end Bag
