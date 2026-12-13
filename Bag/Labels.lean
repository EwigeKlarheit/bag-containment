import Bag.Charge

namespace Bag
open Charge

variable {α : Type*} [SemilatticeSup α] [OrderBot α] [Info α]

/-- The three powers of T and ten conjugating arrays are input labels.
    The unit array is read at sorted endpoint indices. -/
structure Labels (α : Type*) where
  x : Ix → α
  unit : Arr α
  T : Arr α
  T₂ : Arr α
  T₃ : Arr α
  G : Action → Bool → Arr α
  Z : Ix → α
  D₂ : Fin 2 → Ix → α
  D₃ : Fin 3 → Ix → α

instance : Fintype Action :=
  ⟨{.stay,.inc₂,.inc₃,.dec₂,.dec₃},by intro a; cases a <;> decide⟩

namespace Labels
variable (r : Labels α) {e : ℝ}

def E (i j : Ix) := r.unit (min i j) (max i j)

def frame : Frame α where
  x := r.x
  out := other r.x
  E := r.E
  sym i j := by simp [E,min_comm i j,max_comm i j]
  D := H (r.x 0)
  apart := Charge.apart r.x

def quality (A : Arr α) : Charge :=
  (pairs fun i j => cond (A i j) (r.x i ⊔ r.x j) ⊞ cond (r.x i) (A i j ⊔ r.x j) ⊞
    cond (r.x j) (A i j ⊔ r.x i) ⊞ mi (A i j) (r.x i) ⊞ mi (A i j) (r.x j)) ⊞
  (triples fun i j k => cond (A i k) (r.E i j ⊔ A j k) ⊞ cond (A i k) (A i j ⊔ r.E j k))

theorem quality_iff (A : Arr α) : (r.quality A).Spec e ↔ Good r.frame e A := by
  constructor
  · rintro ⟨p,q⟩
    refine ⟨?_,fun {i j k} a b c => (q i j k a b c).1,fun {i j k} a b c => (q i j k a b c).2⟩
    intro i j h
    obtain ⟨g,l,m,u,v⟩ := p i j h
    exact ⟨h,g,l,m,u,v⟩
  · intro p
    exact ⟨fun _ _ a => ⟨(p.edge a).gen,(p.edge a).left,(p.edge a).right,
      (p.edge a).lfree,(p.edge a).rfree⟩,fun _ _ _ a b c => ⟨p.before a b c,p.after a b c⟩⟩

theorem compare {i j : Ix} (p : Good r.frame e r.E) (ne : i ≠ j) :
    H (r.x i) ≤ H (r.x j) + 2*e := by
  have l := (p.edge ne).left
  have f := (p.edge ne).lfree
  change I (r.E i j) (r.x i) ≤ e at f
  change C (r.x i) (r.E i j ⊔ r.x j) ≤ e at l
  rw [i_sym,i_eq] at f
  rw [sup_comm] at l
  linarith only [f,l,che (r.x j) (r.E i j),c_via (r.x i) (r.x j) (r.E i j)]

/-- All charges in this block vanish on the finite permutation model. -/
def origin : Charge :=
  tc r.x ⊞ r.quality r.E ⊞ r.quality r.T ⊞ r.quality r.T₂ ⊞ r.quality r.T₃ ⊞
    (triples fun i j k => cond (r.T₂ i k) (r.T i j ⊔ r.T j k)) ⊞
    (quads fun i h l j => cond (r.T₃ i j) (r.T i h ⊔ (r.T h l ⊔ r.T l j)))

def start (he : r.origin.val ≤ e) : Start r.frame (4*e) := by
  have full := r.origin.sound he
  have t := full.1
  have p := (r.quality_iff r.E).mp full.2.1
  have a := full.2.2.1
  have b := full.2.2.2.1
  have c := full.2.2.2.2.1
  have sq := full.2.2.2.2.2.1
  have cu := full.2.2.2.2.2.2
  have pos := r.origin.nonneg.trans he
  have inc : e ≤ 4*e := by linarith
  refine ⟨r.T,r.T₂,r.T₃,⟨by linarith,?_,?_,?_⟩,p.enlarge inc,
    ((r.quality_iff _).mp a).enlarge inc,((r.quality_iff _).mp b).enlarge inc,
    ((r.quality_iff _).mp c).enlarge inc,?_,?_⟩
  · intro i
    change H (r.x 0) - 4*e ≤ H (r.x i)
    by_cases hi : 0 = i
    · rw [hi]; linarith
    linarith only [pos,r.compare p hi]
  · intro i
    change H (r.x i) ≤ H (r.x 0) + 4*e
    by_cases hi : i = 0
    · rw [hi]; linarith
    linarith only [pos,r.compare p hi]
  · exact fun i => (tc_bound r.x i).trans (le_trans t inc)
  · exact fun {i h j} a b c => le_trans (sq i h j a b c) inc
  · exact fun {i h l j} a b c d f g => le_trans (cu i h l j a b c d f g) inc

@[simp] theorem start_T (he : r.origin.val ≤ e) : (r.start he).zero = r.T := rfl
@[simp] theorem start_T₂ (he : r.origin.val ≤ e) : (r.start he).two = r.T₂ := rfl
@[simp] theorem start_T₃ (he : r.origin.val ≤ e) : (r.start he).three = r.T₃ := rfl

def first : Action → Arr α
  | .dec₂ => r.T₂
  | .dec₃ => r.T₃
  | _ => r.T

def last : Action → Arr α
  | .inc₂ => r.T₂
  | .inc₃ => r.T₃
  | _ => r.T

theorem at_first (he : r.origin.val ≤ e) (a : Action) :
    (r.start he).W a.u₀ a.v₀ = r.first a := by
  cases a <;> simp [Action.u₀,Action.v₀,first]

theorem at_last (he : r.origin.val ≤ e) (a : Action) :
    (r.start he).W a.u₁ a.v₁ = r.last a := by
  cases a <;> simp [Action.u₁,Action.v₁,last]

end Labels
end Bag
