import Bag.EffectiveHookGap

namespace Bag.Effective.Sel
open Raw Corridor Finset
open scoped Classical
noncomputable section
variable {R D : Type} {a : R → Type} [Fintype D]
variable [Fintype R] [∀ r, Fintype (a r)]
variable (m : Layout (Hub.ar (ar a))) (q p : CQ a) (d : Input a D) (t b : D)

theorem isolated (m : Layout a) (u : Input a D) (w : D → ℕ) :
    ∃ (X : Type) (_ : Fintype X) (e : D → X) (g : Input binary X) (j : X),
      Gadget.Realizes e u (Gadget.read (branch m) g) ∧
      (∀ x, edge g (e x) j = w x) ∧
      (∀ x, edge g x j ≠ 0 → x ∈ Set.range e) ∧
      (∀ x y k, edge g (e x) k ≠ 0 → edge g (e y) k ≠ 0 → k ≠ j → x = y) := by
  let s := model m u
  refine ⟨Option (Domain m u),inferInstance,some ∘ Sum.inl,s.spike w,none,
    spike_model m u w,fun _ => rfl,?_,?_⟩
  · rintro (_|x|x) h
    · exact (h rfl).elim
    · exact ⟨x,rfl⟩
    · exact (h rfl).elim
  · rintro x y (_|j) hx hy ne
    · contradiction
    · apply s.src_eq (z:=j)
      · by_contra no; exact hx (if_neg no)
      · by_contra no; exact hy (if_neg no)

theorem oracle_exists :
    ∃ (X : Type) (_ : Fintype X) (e : D → X) (g : Input binary X),
      Nonempty (Oracle m q d t b e g) := by
  obtain ⟨X,fin,e,g,j,r,w,k,v⟩ := isolated m (Hub.single (feed (lift q d t b)) t) (lift q d t b).E
  exact ⟨X,fin,e,g,⟨⟨r,j,w,k,v⟩⟩⟩

theorem wired_gap (ne : t ≠ b) (hq : q.Safe) (hp : p.Safe) (h : p.eval d < q.eval d) :
    ¬ (wired m (Q q p)).Bag (wired m (P' q p)) := by
  intro le
  obtain ⟨X,fin,e,g,⟨r⟩⟩ := oracle_exists m q d t b
  exact (r.gap p ne hq hp h).not_ge (le X g)

#print axioms oracle_exists
#print axioms wired_gap
end
end Bag.Effective.Sel
