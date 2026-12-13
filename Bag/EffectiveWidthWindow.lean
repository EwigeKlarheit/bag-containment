import Bag.EffectiveMeshSpace

/- Each information column lives on an interval. A support variable
   lives on the intersection of its columns' intervals. Repetitions
   of an entire support or of its atoms cost no additional slots. -/
namespace Bag.Effective.Mesh.Grid
open Finset
open scoped Classical
noncomputable section
variable {I W : Type}

def Full (b : Plan I W) : Prop :=
  ∀ w, (∃ i, b.atom i = w) ∨ (∃ l ∈ b.pos, b.node l = w) ∨
    (∃ l ∈ b.neg, ∃ s, s <:+ l ∧ b.node s = w) ∨ b.node [] = w

structure Window (b : Plan I W) (d a : ℕ) where
  bag : ℕ → Finset I
  bound : ∀ t, (bag t).card ≤ d
  all : ∀ i, ∃ t, i ∈ bag t
  span : ∀ t u v, t ≤ u → u ≤ v → ∀ i, i ∈ bag t → i ∈ bag v → i ∈ bag u
  locate : ∀ l ∈ b.pos ++ b.neg, l.length ≤ a ∧ ∃ t, ∀ i ∈ l, i ∈ bag t

def short (s : Finset I) : ℕ → Finset (List I)
  | 0 => {[]}
  | a+1 => insert [] ((s ×ˢ short s a).image (fun p => p.1 :: p.2))

def capacity (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => d * capacity d a + 1

theorem mem_short {s : Finset I} {l : List I} {a : ℕ} (h : l.length ≤ a)
    (m : ∀ i ∈ l, i ∈ s) : l ∈ short s a := by
  induction a generalizing l with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
    exact mem_singleton_self _
  | succ a ih =>
    cases l with
    | nil => exact mem_insert_self _ _
    | cons i l =>
      rw [short]
      exact mem_insert_of_mem (mem_image.mpr ⟨(i,l),mem_product.mpr
        ⟨m _ List.mem_cons_self,ih (Nat.le_of_succ_le_succ h)
          (fun j hj => m _ (List.mem_cons_of_mem _ hj))⟩,rfl⟩)

theorem card_short {s : Finset I} {d : ℕ} (h : s.card ≤ d) (a : ℕ) :
    (short s a).card ≤ capacity d a := by
  induction a with
  | zero => simp [short,capacity]
  | succ a ih =>
    rw [short,capacity]
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul h ih

namespace Window
variable {b : Plan I W} {d a : ℕ}
  (win : Window b d a) (π : W → Finset I) (view : Views b π) (full : Full b)
variable [Fintype W]

def active (t : ℕ) := univ.filter (fun w => π w ⊆ win.bag t)

theorem mem (w : W) (t) : w ∈ win.active π t ↔ π w ⊆ win.bag t := by
  simp [active]

theorem interval (t u v) (e : t ≤ u) (f : u ≤ v) (w : W)
    (ht : w ∈ win.active π t) (hv : w ∈ win.active π v) :
    w ∈ win.active π u :=
  (win.mem _ _ _).mpr (fun i hi => win.span t u v e f i
    ((win.mem _ _ _).mp ht hi) ((win.mem _ _ _).mp hv hi))

include view in
theorem atom (t) (i : I) (h : i ∈ win.bag t) : b.atom i ∈ win.active π t := by
  rw [mem,view.atom]
  exact singleton_subset_iff.mpr h

omit [Fintype W] in
include view full in
theorem repr (w : W) : (∃ i, b.atom i = w) ∨
    (∃ l, b.node l = w ∧ π w = l.toFinset ∧ l.length ≤ a ∧
      ∃ t, ∀ i ∈ l, i ∈ win.bag t) := by
  rcases full w with r|⟨l,hl,rfl⟩|⟨l,hl,s,hs,rfl⟩|e
  · exact .inl r
  · exact .inr ⟨l,rfl,view.pos l hl,win.locate l (List.mem_append_left _ hl)⟩
  · obtain ⟨le,t,ht⟩ := win.locate l (List.mem_append_right _ hl)
    exact .inr ⟨s,rfl,view.neg l hl s hs,hs.length_le.trans le,t,fun _ h => ht _ (hs.subset h)⟩
  · subst w
    exact .inr ⟨[],rfl,view.base,Nat.zero_le _,0,by simp⟩

include view full in
theorem everywhere (w : W) : ∃ t, w ∈ win.active π t := by
  rcases win.repr π view full w with ⟨i,rfl⟩|⟨l,rfl,h,_,t,ht⟩
  · obtain ⟨t,ht⟩ := win.all i
    exact ⟨t,win.atom _ view t _ ht⟩
  · refine ⟨t,(win.mem _ _ _).mpr ?_⟩
    rw [h]
    exact fun i hi => ht i (List.mem_toFinset.mp hi)

include view full in
theorem size (t : ℕ) : (win.active π t).card ≤ d + capacity d a := by
  have sub : win.active π t ⊆ (win.bag t).image b.atom ∪ (short (win.bag t) a).image b.node := by
    intro w hw
    have h := (win.mem _ _ _).mp hw
    apply mem_union.mpr
    rcases win.repr π view full w with ⟨i,rfl⟩|⟨l,rfl,m,le,_⟩
    · rw [view.atom] at h
      exact .inl (mem_image_of_mem _ (singleton_subset_iff.mp h))
    · rw [m] at h
      exact .inr (mem_image_of_mem _ (mem_short le (fun _ hi => h (List.mem_toFinset.mpr hi))))
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (win.bound t))
      (card_image_le.trans (card_short (win.bound t) a))))

#print axioms size
#print axioms everywhere
end Window
end
end Bag.Effective.Mesh.Grid
