import Bag.LoopBlock
import Mathlib.Data.Fintype.Option

namespace Bag.Reg

abbrev Control (b : Block) (n : ℕ) := Fin (n+1) ⊕ Option b.L

namespace Control

def beginAt (b : Block) (n : ℕ) : Control b n := .inl (Fin.last n)
def entry (b : Block) (n : ℕ) : b.L → Control b n := fun a => .inr (some a)
def terminal (b : Block) (n : ℕ) : Control b n := .inr none

def code (b : Block) (n : ℕ) : Control b n → Ins (Control b n)
  | .inl ⟨0,_⟩ => .stay (entry b n b.start)
  | .inl ⟨k+1,h⟩ => .add₂ (.inl ⟨k,by omega⟩)
  | .inr none => .halt
  | .inr (some a) => (b.code a).map (Sum.elim (entry b n) (fun _ => terminal b n))

theorem fits (b : Block) (n : ℕ) :
    Fits b (code b n) (entry b n) (fun _ => terminal b n) := fun _ => rfl

theorem load (b : Block) (n u k : ℕ) (h : k < n+1) :
    Progress (code b n) (.inl ⟨k,h⟩) u 0 (entry b n b.start) (u+k) 0 := by
  induction k generalizing u with
  | zero => exact BlockSteps.finish rfl (.hold ..)
  | succ k ih =>
    rw [show u+k.succ = u+1+k by omega]
    exact BlockSteps.before rfl (.plus₂ ..) (ih (u+1) (by omega))

theorem load_all (b : Block) (n : ℕ) :
    Progress (code b n) (beginAt b n) 0 0 (entry b n b.start) n 0 := by
  simpa only [Nat.zero_add] using load b n 0 n (Nat.lt_succ_self _)

def halt (b : Block) (n : ℕ) : Prop :=
  ∃ t, Ends (code b (2^n)) t (beginAt b (2^n)) 0 0

theorem halt_iff (a : Cmd) (b : Block) (hc : Compiles evalStore a b) (n : ℕ) :
    halt b n ↔ Terminates a n := by
  have h := hc _ _ _ (fits b (2^n))
  have pos := Nat.pow_pos (n:=n) (by decide : 0 < 2)
  have setup := load_all b (2^n)
  constructor
  · rintro ⟨t,e⟩
    obtain ⟨_,_,run⟩ := setup.shrink e
    obtain ⟨k,_,_,g,_,_⟩ := h.back pos run
    exact ⟨evalStore k,by rwa [store_input] at g⟩
  rintro ⟨y,e⟩
  rw [← store_input n] at e
  obtain ⟨k,_,_,q⟩ := h.out pos e
  exact (setup.chain q).before_stop (.stop rfl)

end Control
end Bag.Reg
