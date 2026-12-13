import Bag.EffectiveNatural

/- Fixed control columns have layer zero. A moving instruction can
   reference only its own and its successor's layers. The cardinality
   of the bags is independent of both input n and coefficient sizes. -/
namespace Bag.Effective.Slide
open Reg Finset
open scoped Classical
noncomputable section

def bag (d : Index) (t : ℕ) : Finset (Col d) :=
  univ.filter (fun p => p.2.val = 0 ∨ p.2.val = t ∨ p.2.val = t+1)

theorem mem (d : Index) (t : ℕ) (p : Col d) :
    p ∈ bag d t ↔ p.2.val = 0 ∨ p.2.val = t ∨ p.2.val = t+1 := by simp [bag]

theorem span (d : Index) (t u v : ℕ) (a : t ≤ u) (b : u ≤ v) (p : Col d)
    (l : p ∈ bag d t) (r : p ∈ bag d v) : p ∈ bag d u := by
  rw [mem] at l r ⊢
  omega

theorem bound (d : Index) (t : ℕ) : (bag d t).card ≤ (d.1+1)*3 := by
  let f : Col d → Fin (d.1+1) × ℕ := fun p => (p.1,p.2.val)
  have inj : Function.Injective f := fun i j h =>
    Prod.ext (congrArg (fun p : Fin (d.1+1) × ℕ => p.1) h)
      (Fin.ext (congrArg (fun p : Fin (d.1+1) × ℕ => p.2) h))
  have sub : (bag d t).image f ⊆ (univ : Finset (Fin (d.1+1))) ×ˢ {0,t,t+1} := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_univ _,by simpa only [f,mem_insert,mem_singleton] using (mem d t j).mp hj⟩
  rw [← card_image_of_injective (bag d t) inj]
  apply (card_le_card sub).trans
  rw [card_product,card_univ,Fintype.card_fin]
  apply Nat.mul_le_mul_left
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  simp

def Local (d : Index) (a : ℕ) (s : Sides) : Prop :=
  ∀ l, l ∈ s.1 ∨ l ∈ s.2 → l.length ≤ a ∧ ∃ t, ∀ i ∈ l, read d i ∈ bag d t

namespace Local
variable {d : Index} {a : ℕ} {s w : Sides}

theorem add (h : Local d a s) (g : Local d a w) : Local d a (plus s w) := by
  intro l e
  simp only [plus,List.mem_append] at e
  rcases e with (e|e)|(e|e)
  · exact h _ (.inl e)
  · exact g _ (.inl e)
  · exact h _ (.inr e)
  · exact g _ (.inr e)

theorem rev (h : Local d a s) : Local d a (swap s) :=
  fun l e => h l (Or.symm e)

theorem times (h : Local d a s) (k : ℕ) : Local d a (scale k s) := by
  have sub (l : Terms) (x : Support) (e : x ∈ (List.replicate k l).flatten) : x ∈ l := by
    obtain ⟨p,hp,hx⟩ := List.mem_flatten.mp e
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hp
    exact hx
  exact fun l e => h l (e.imp (sub _ _) (sub _ _))

theorem sum {n : ℕ} {f : ℕ → Sides} (h : ∀ i, i < n → Local d a (f i)) :
    Local d a (total n f) := by
  intro l e
  rcases e with e|e
  · obtain ⟨i,hi,hl⟩ := List.mem_flatMap.mp e
    exact h i (List.mem_range.mp hi) l (.inl hl)
  · obtain ⟨i,hi,hl⟩ := List.mem_flatMap.mp e
    exact h i (List.mem_range.mp hi) l (.inr hl)

theorem cut (h : Local d a s) : Local d a (trim s) := by
  have sub (l : Terms) (x : Support) (e : x ∈ l.flatMap keep) : x ∈ l := by
    obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp e
    cases p with
    | nil => cases hx
    | cons i l => exact List.mem_singleton.mp hx ▸ hp
  exact fun l e => h l (e.imp (sub _ _) (sub _ _))

end Local

def lettersBound (c : Block) := max (Fintype.card (Glyph c 0)) (Fintype.card (Glyph c 1))

theorem near (c : Block) (n m k : ℕ) (small : m ≤ 1) (ok : k+m ≤ n)
    (g : Glyph c m) : read (dims c n) (addr c k g) ∈ bag (dims c n) k := by
  rw [mem]
  change min (coord c k g) n = 0 ∨ min (coord c k g) n = k ∨ min (coord c k g) n = k+1
  cases g with
  | X s _ | Y s _ _ | R s _ _ _ =>
    rcases s with ⟨i|i,t⟩
    · simp only [coord]; omega
    · simp [coord]
  | _ => simp [coord]

theorem packed (c : Block) (n m k : ℕ) (small : m ≤ 1) (ok : k+m ≤ n)
    (f : Form (Glyph c m)) : Local (dims c n) (lettersBound c) (pack (addr c k) f) := by
  have bound : Fintype.card (Glyph c m) ≤ lettersBound c := by
    rcases show m = 0 ∨ m = 1 by omega with rfl|rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  intro l e
  have ex : ∃ s : Finset (Glyph c m), s.toList.map (addr c k) = l := by
    rcases e with e|e <;> obtain ⟨s,_,eq⟩ := List.mem_map.mp e <;> exact ⟨s,eq⟩
  obtain ⟨s,rfl⟩ := ex
  refine ⟨?_,k,?_⟩
  · rw [List.length_map,length_toList]
    exact (card_le_univ s).trans bound
  · intro i hi
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hi
    exact near c n m k small ok g

theorem formula (c : Block) (n : ℕ) :
    Local (dims c n) (lettersBound c) (trim (encodeTerms c n)) := by
  have fixed := packed c n 0 0 (by decide) (by omega) (stat c)
  have dyns : Local (dims c n) (lettersBound c)
      (total n (fun k => pack (addr c k) (dyn c))) :=
    Local.sum (fun i hi => packed c n 1 i (by decide) hi (dyn c))
  have signal := packed c n 0 n (by decide) (by omega) (sig c)
  exact (((fixed.add dyns).times K₀).add signal.rev).cut

#print axioms bound
#print axioms formula
end
end Bag.Effective.Slide
