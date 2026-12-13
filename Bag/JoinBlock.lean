import Bag.Walk
import Bag.Register
import Mathlib.Data.Fintype.Sum

namespace Bag.Reg
variable {σ : Type} {p : σ → Ins σ}

def Block.join (a b : Block) (loop : Bool) : Block where
  L := a.L ⊕ b.L
  start := Sum.inl a.start
  code
  | .inl x => (a.code x).map (Sum.elim (fun y => .inl (.inl y)) (fun k =>
      if loop && !k then .inr false else .inl (.inr b.start)))
  | .inr x => (b.code x).map (Sum.elim (fun y => .inl (.inr y)) (fun _ =>
      if loop then .inl (.inl a.start) else .inr false))

theorem map_twice {α β : Type} (op : Ins α) (f : α → β) (g : β → σ) :
    (op.map f).map g = op.map (g ∘ f) := by cases op <;> rfl

theorem split_control (a b : Block) (loop : Bool) (j : (a.join b loop).L → σ)
    (t : σ) (h : Fits (a.join b loop) p j (fun _ => t)) :
    Fits a p (j ∘ Sum.inl) (fun k => if loop && !k then t else j (.inr b.start)) ∧
    Fits b p (j ∘ Sum.inr) (fun _ => if loop then j (.inl a.start) else t) := by
  constructor
  · intro l
    specialize h (.inl l)
    dsimp only [Block.join] at h
    rw [map_twice] at h
    refine h.trans (congrArg (fun f => (a.code l).map f) ?_)
    funext z
    rcases z with x|(_|_) <;> cases loop <;> rfl
  intro l
  specialize h (.inr l)
  dsimp only [Block.join] at h
  rw [map_twice] at h
  refine h.trans (congrArg (fun f => (b.code l).map f) ?_)
  funext z
  rcases z with x|k <;> cases loop <;> rfl

/-- Forward simulation and a strictly decreasing halting-time measure
    for the converse. Both hold inside *any* surrounding finite control. -/
structure Sim (read : ℕ → Memory) (a : Cmd) (p : σ → Ins σ) (s t : σ) : Prop where
  out : ∀ {m y}, 0 < m → Exec a (read m) y →
    ∃ k, 0 < k ∧ read k = y ∧ Progress p s m 0 t k 0
  back : ∀ {m n}, 0 < m → Ends p n s m 0 →
    ∃ k l, 0 < k ∧ Exec a (read m) (read k) ∧ l < n ∧ Ends p l t k 0

def Compiles (read : ℕ → Memory) (a : Cmd) (b : Block) : Prop :=
  ∀ {σ : Type} (p : σ → Ins σ) (j : b.L → σ) (t : σ), Fits b p j (fun _ => t) →
    Sim read a p (j b.start) t

variable {read : ℕ → Memory} {s u t : σ} {f g : Cmd} {a b : Block}

theorem Sim.seq (A : Sim read f p s u) (B : Sim read g p u t) :
    Sim read (.seq f g) p s t := by
  constructor
  · intro m y pos e
    cases e with
    | seq e₁ e₂ =>
      obtain ⟨k,h,kx,r⟩ := A.out pos e₁
      rw [← kx] at e₂
      obtain ⟨l,h',ly,r'⟩ := B.out h e₂
      exact ⟨l,h',ly,r.chain r'⟩
  intro m n pos e
  obtain ⟨k,l,h,f₁,lt,q⟩ := A.back pos e
  obtain ⟨z,w,h',f₂,le,r⟩ := B.back h q
  exact ⟨z,w,h',.seq f₁ f₂,Nat.lt_trans le lt,r⟩

theorem Compiles.seq (A : Compiles read f a) (B : Compiles read g b) :
    Compiles read (.seq f g) (a.join b false) := by
  intro σ p j t h
  obtain ⟨h₁,h₂⟩ := split_control a b false j t h
  exact (A p (j ∘ Sum.inl) (j (.inr b.start)) h₁).seq (B p (j ∘ Sum.inr) t h₂)

end Bag.Reg
