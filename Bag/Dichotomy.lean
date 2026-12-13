import Bag.RankHalt
namespace Bag

variable {σ : Type*}
abbrev Cfg (σ : Type*) := σ × ℕ × ℕ

def execute (s : σ) : Ins σ → ℕ → ℕ → Cfg σ
  | .halt,u,v => (s,u,v)
  | .stay d,u,v => (d,u,v)
  | .add₂ d,u,v => (d,u+1,v)
  | .add₃ d,u,v => (d,u,v+1)
  | .test₂ d _,0,v => (d,0,v)
  | .test₂ _ k,u+1,v => (k,u,v)
  | .test₃ d _,u,0 => (d,u,0)
  | .test₃ _ k,u,v+1 => (k,u,v)

theorem execute_correct (s : σ) (i : Ins σ) (u v : ℕ) :
    i = .halt ∨ Fires i u v (execute s i u v).1 (execute s i u v).2.1 (execute s i u v).2.2 := by
  cases i with
  | halt => exact .inl rfl
  | stay d => exact .inr (.hold ..)
  | add₂ d => exact .inr (.plus₂ ..)
  | add₃ d => exact .inr (.plus₃ ..)
  | test₂ d k => cases u <;> [exact .inr (.empty₂ ..);exact .inr (.minus₂ ..)]
  | test₃ d k => cases v <;> [exact .inr (.empty₃ ..);exact .inr (.minus₃ ..)]

variable (prog : σ → Ins σ) (s : σ)

def path : ℕ → Cfg σ
  | 0 => (s,0,0)
  | t+1 =>
    let p := path t
    execute p.1 (prog p.1) p.2.1 p.2.2

def machine : Run prog where
  pc t := (path prog s t).1
  u t := (path prog s t).2.1
  v t := (path prog s t).2.2
  u0 := rfl
  v0 := rfl

def Stops : Prop := ∃ t, prog (machine prog s |>.pc t) = .halt

theorem running (t : ℕ) (h : prog ((machine prog s).pc t) ≠ .halt) :
    (machine prog s).fires t :=
  (execute_correct _ _ _ _).resolve_left h

theorem forever (h : ¬ Stops prog s) : ∀ t, (machine prog s).fires t :=
  fun t => running prog s t (fun e => h ⟨t,e⟩)

theorem finished (h : Stops prog s) : ∃ n, (∀ t < n, (machine prog s).fires t) ∧
    prog ((machine prog s).pc n) = .halt := by
  classical
  unfold Stops at h
  exact ⟨Nat.find h,fun t ht => running prog s t (Nat.find_min h ht),Nat.find_spec h⟩

variable [Fintype σ]

/-- The statement of the output inequality, for an arbitrary interpretation
    of its finite table of variables. -/
def Law {α : Type*} [SemilatticeSup α] [OrderBot α] [Info α]
    (v : Values (St σ) α) (N : ℝ := 10^30) :=
  v.signal (s,0) ≤ N * (v.penalty (slow prog)).val

theorem sound {α : Type*} [SemilatticeSup α] [OrderBot α] [Info α] [Extract α]
    (h : ¬ Stops prog s) (v : Values (St σ) α) : Law prog s v :=
  universal (machine prog s) v (forever prog s h)

namespace Rank
variable (K : Type*) [DivisionRing K]

def ValidFor (N : ℝ) :=
  ∀ (Ω : Type) [Fintype Ω] (v : Values (St σ) (Space K Ω)), Law prog s v N

theorem failure (h : Stops prog s) (N : ℝ) (nonneg : 0 ≤ N) :
    ¬ ValidFor prog s K N := by
  obtain ⟨n,a,b⟩ := finished prog s h
  obtain ⟨Ω,inst,v,lt⟩ := halts (machine prog s) K n a b N nonneg
  exact fun val => not_lt_of_ge (val Ω v) lt

/-- All finite-rank interpretations over any one fixed division ring. -/
theorem equivalence : ValidFor prog s K (10^30) ↔ ¬ Stops prog s :=
  ⟨fun v h => failure prog s K h _ (by norm_num) v,
    fun h _ _ v => sound prog s h v⟩

theorem any_factor : (∃ N, 0 ≤ N ∧ ValidFor prog s K N) ↔ ¬ Stops prog s := by
  constructor
  · rintro ⟨N,nn,val⟩ h
    exact failure prog s K h N nn val
  exact fun h => ⟨10^30,by norm_num,(equivalence prog s K).mpr h⟩

end Rank
#print axioms sound
#print axioms Rank.equivalence
#print axioms Rank.any_factor
end Bag
