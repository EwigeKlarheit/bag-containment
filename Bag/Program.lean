import Bag.Rules
import Bag.Instruction

namespace Bag
open Start

variable {σ : Type*}

variable {α : Type*} [SemilatticeSup α] [OrderBot α] [Info α]
variable {b : Frame α} {e : ℝ} {s : Start b e}
variable {S T U Y Z : Ix → α} {a : Action} {u v w t n p : ℕ}

def Direct (s : Start b e) (Z S : Ix → α) (a : Action) (T : Ix → α) : Prop :=
  ∃ r : Exit s Z a T, ∀ i, C (S i) (r.Y i) ≤ e

/-- The zero exit goes to T, the decrement exit to U. A zero residue
    selects the latter. Each wrong-branch constraint uses (73). -/
def Test (d : Residue s Z p) (S : Ix → α) (a : Action) (T U : Ix → α) : Prop :=
  ∃ (r : Exit s Z .stay T) (r' : Exit s Z a U),
    (∀ i, C (S i) (r.Y i ⊔ r'.Y i) ≤ e) ∧
    (∀ (j : Fin p) i, if j.val = 0 then J (r.Y i) (d.D j i) (r'.Y i) ≤ e
      else J (r'.Y i) (d.D j i) (r.Y i) ≤ e)

theorem Direct.fires (r : Direct s Z S a T) (move : Shifted a u v w t)
    (h : u+v ≤ n) (k : w+t ≤ n) : Nonempty (Event s S T Z u v w t n) := by
  obtain ⟨r,sel⟩ := r
  exact ⟨r.event (.inl sel) move h k⟩

theorem Test.zero {d : Residue s Z p} (r : Test d S a T U)
    (pick : code u v % p ≠ 0) (h : u+v ≤ n) : Nonempty (Event s S T Z u v u v n) := by
  obtain ⟨r,r',cover,wrong⟩ := r
  have sel : Chosen s S r.Y Z u v := by
    refine .inr ⟨r'.Y,d.get,r'.loc,fun _ => d.loc _,d.begin0,d.shift,cover,fun i => ?_⟩
    have w' := wrong ⟨code u v % p, Nat.mod_lt _ d.pos⟩ i
    simpa only [Residue.get, if_neg pick] using w'
  exact ⟨r.event sel ⟨u,v,by simp [Action.u₀,Action.v₀,Action.u₁,Action.v₁]⟩ h h⟩

theorem Test.pos {d : Residue s Z p} (r : Test d S a T U)
    (pick : code u v % p = 0) (move : Shifted a u v w t)
    (h : u+v ≤ n) (k : w+t ≤ n) : Nonempty (Event s S U Z u v w t n) := by
  obtain ⟨r,r',cover,wrong⟩ := r
  have sel : Chosen s S r'.Y Z u v := by
    refine .inr ⟨r.Y,d.get,r.loc,fun _ => d.loc _,d.begin0,d.shift,
      fun i => by rw [sup_comm]; exact cover i,fun i => ?_⟩
    have w' := wrong ⟨code u v % p, Nat.mod_lt _ d.pos⟩ i
    simpa only [Residue.get, if_pos pick] using w'
  exact ⟨r'.event sel move h k⟩

variable {X : σ → Ix → α} {d₂ : Residue s Z 2} {d₃ : Residue s Z 3}
variable {op : Ins σ} {dst : σ}

def Valid (X : σ → Ix → α) (d₂ : Residue s Z 2) (d₃ : Residue s Z 3)
    (S : Ix → α) : Ins σ → Prop
  | .halt => True
  | .stay d => Direct s Z S .stay (X d)
  | .add₂ d => Direct s Z S .inc₂ (X d)
  | .add₃ d => Direct s Z S .inc₃ (X d)
  | .test₂ d k => Test d₂ S .dec₂ (X d) (X k)
  | .test₃ d k => Test d₃ S .dec₃ (X d) (X k)

theorem Valid.fires (r : Valid X d₂ d₃ S op) (step' : Fires op u v dst w t)
    (h : u+v ≤ n) (k : w+t ≤ n) : Nonempty (Event s S (X dst) Z u v w t n) := by
  cases step' with
  | hold d u v =>
    exact Direct.fires r ⟨u,v,by simp [Action.u₀,Action.v₀,Action.u₁,Action.v₁]⟩ h k
  | plus₂ d u v | plus₃ d u v =>
    exact Direct.fires r ⟨u,v,by simp [Action.u₀,Action.v₀,Action.u₁,Action.v₁,Nat.add_comm]⟩ h k
  | empty₂ d k v => exact Test.zero r (by simp [two_residue]) h
  | empty₃ d k u => exact Test.zero r (by simp [three_residue]) h
  | minus₂ d k' u v =>
    exact Test.pos r (by simp [two_residue]) ⟨w,v,by simp [Action.u₀,Action.v₀,Action.u₁,Action.v₁,Nat.add_comm]⟩ h k
  | minus₃ d k' u v =>
    exact Test.pos r (by simp [three_residue]) ⟨u,t,by simp [Action.u₀,Action.v₀,Action.u₁,Action.v₁,Nat.add_comm]⟩ h k

#print axioms Valid.fires
end Bag
