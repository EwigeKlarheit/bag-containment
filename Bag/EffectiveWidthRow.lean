import Bag.EffectiveWidthWindow
import Bag.EffectiveWidthFront
namespace Bag.Effective.Mesh.Grid
open Raw Raw.Width
open Finset
open scoped Classical
noncomputable section
variable {V I W : Type} {b : Plan I W} {d a : ℕ}

/- A local row includes both its root and all used support nodes;
    every recursive split in the negative tree is a suffix. -/
namespace Window
variable [Fintype W] (win : Window b d a) (π : W → Finset I)
  (view : Views b π) (full : Full b)

def rowBags (t : ℕ) : Finset (Unit ⊕ W) := univ.disjSum (win.active π t)

abbrev name (w : W) : V ⊕ Unit ⊕ W := .inr (.inr w)
abbrev root : V ⊕ Unit ⊕ W := .inr (.inl ())

theorem name_mem (w : W) (t : ℕ) (hw : w ∈ win.active π t) :
    Free (win.rowBags π t) (name (V:=V) w) := inr_mem_disjSum.mpr hw

theorem root_mem (t : ℕ) : Free (win.rowBags π t) (root (V:=V)) :=
  inl_mem_disjSum.mpr (mem_univ _)

include view in
theorem node_neg (l : List I) (hl : l ∈ b.neg) (s : List I) (hs : s <:+ l)
    (t : ℕ) (ht : ∀ i ∈ l, i ∈ win.bag t) : b.node s ∈ win.active π t := by
  rw [mem,view.neg l hl s hs]
  exact fun _ h => ht _ (hs.subset (List.mem_toFinset.mp h))

include view in
theorem tree (v : V) (l : List I) (hl : l ∈ b.neg) (s : List I) (hs : s <:+ l)
    (t : ℕ) (ht : ∀ i ∈ l, i ∈ win.bag t) :
    ∀ u ∈ rTree b name (.inl v) root s, Fits u (win.rowBags π t) := by
  induction s with
  | nil =>
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    rintro (_|_)
    · trivial
    · exact win.name_mem _ _ t (win.node_neg _ view l hl [] hs t ht)
  | cons i s ih =>
    have tail := (List.suffix_cons _ _).trans hs
    have cur := win.name_mem (V:=V) π _ t (win.node_neg _ view l hl _ hs t ht)
    have prv := win.name_mem (V:=V) π _ t (win.node_neg _ view l hl s tail t ht)
    have val := win.name_mem (V:=V) π _ t (win.atom _ view t i (ht i (hs.subset List.mem_cons_self)))
    intro u hu
    rw [rTree] at hu
    simp only [List.cons_append,List.nil_append,List.mem_cons] at hu
    rcases hu with rfl|rfl|hr
    · intro j; fin_cases j
      · exact win.root_mem _ _
      · exact prv
      · exact val
    · intro j; fin_cases j
      · exact prv
      · exact val
      · exact cur
    · exact ih tail u hr

include view full in
theorem capture (idx : List I → ℕ) (v : V) (u : Atom ar (V ⊕ Unit ⊕ W))
    (hu : u ∈ rBody b idx name (.inl v) root) : ∃ t, Fits u (win.rowBags π t) := by
    simp only [rBody,List.mem_append,List.mem_singleton,List.mem_map,List.mem_flatMap] at hu
    rcases hu with ((rfl|⟨w,_,rfl⟩)|⟨l,hl,ha⟩)|⟨l,hl,ha⟩
    · refine ⟨0,?_⟩
      rintro (_|_)
      · trivial
      · exact win.root_mem _ _
    · obtain ⟨t,ht⟩ := win.everywhere π view full w
      refine ⟨t,?_⟩
      intro j; fin_cases j
      · exact win.root_mem _ _
      · trivial
      · exact win.name_mem _ _ _ ht
    · obtain ⟨_,t,ht⟩ := win.locate l (List.mem_append_left _ hl)
      have hn : b.node l ∈ win.active π t := by
        rw [mem,view.pos l hl]
        exact fun _ h => ht _ (List.mem_toFinset.mp h)
      have node := win.name_mem (V:=V) _ _ t hn
      refine ⟨t,?_⟩
      simp only [rLeaf,List.mem_append,List.mem_replicate,List.mem_singleton,List.mem_map] at ha
      rcases ha with (⟨_,rfl⟩|rfl)|⟨i,hi,rfl⟩
      · rintro (_|_); exact trivial; exact node
      · rintro (_|_); exact trivial; exact node
      · rintro (_|_)
        · exact node
        · exact win.name_mem _ _ t (win.atom _ view t i (ht i hi))
    · obtain ⟨_,t,ht⟩ := win.locate l (List.mem_append_right _ hl)
      have node := win.name_mem (V:=V) _ _ t (win.node_neg _ view l hl _ (List.suffix_refl _) t ht)
      refine ⟨t,?_⟩
      simp only [rTwig,List.mem_append,List.mem_replicate,List.mem_singleton] at ha
      rcases ha with (⟨_,rfl⟩|rfl)|ha
      · rintro (_|_); exact win.root_mem _ _; exact node
      · rintro (_|_); exact win.root_mem _ _; exact node
      · exact win.tree π view v l hl _ (List.suffix_refl _) t ht _ ha

include view full win in
theorem row (idx : List I → ℕ) (v : V) :
    OpenPath (rRow b idx v) (d + capacity d a + 2) := by
  refine ⟨win.rowBags π,?_,?_,?_,?_⟩
  · intro t
    change ((univ : Finset Unit).disjSum (win.active π t)).card ≤ _
    rw [card_disjSum,card_univ,Fintype.card_unit]
    have := win.size π view full t
    omega
  · rintro (⟨⟩|w)
    · exact ⟨0,inl_mem_disjSum.mpr (mem_univ _)⟩
    · obtain ⟨t,ht⟩ := win.everywhere π view full w
      exact ⟨t,inr_mem_disjSum.mpr ht⟩
  · rintro t u r e f (⟨⟩|w) h g
    · exact inl_mem_disjSum.mpr (mem_univ _)
    · exact inr_mem_disjSum.mpr (win.interval π t u r e f w
        (inr_mem_disjSum.mp h) (inr_mem_disjSum.mp g))
  · exact win.capture π view full idx v

include view full win in
theorem left (idx : List I → ℕ) : Width.Path (lhs b idx).body (d + capacity d a + 4) := by
  apply OpenPath.close (k:=d + capacity d a + 2) _ (by simp; omega)
  apply open_lead
  exact ((((open_diag b _).mono (by omega)).join (open_single _)).join
    (open_single _)).join ((win.row π view full idx _).power _)

#print axioms tree
#print axioms row
#print axioms left
end Window
end
end Bag.Effective.Mesh.Grid
