import Bag.JoinBlock
import Bag.BlockOps
import Bag.PrimeStore

namespace Bag.Reg
variable {σ : Type} {p : σ → Ins σ} {s t u : σ}
variable {i : ℕ} {f : Cmd} {b c : Block}

def skip : Block where
  L := Unit
  start := ()
  code _ := .stay (.inr false)

theorem skip_compiles : Compiles evalStore .nop skip := by
  intro σ p j t fits
  have next (m : ℕ) : Progress p (j skip.start) m 0 t m 0 := by
    have e : p (j skip.start) = .stay t := fits ()
    exact BlockSteps.finish e (.hold ..)
  constructor
  · intro m y pos e
    cases e
    exact ⟨m,pos,rfl,next m⟩
  intro m n pos h
  obtain ⟨k,lt,r⟩ := (next m).shrink h
  exact ⟨m,k,pos,.nop _,lt,r⟩

theorem multiply_compiles (mul : Multiply b (prime i)) :
    Compiles evalStore (.add i) b := by
  intro σ p j t fits
  have next := mul p j (fun _ => t) fits
  constructor
  · intro m y pos e
    cases e
    exact ⟨prime i*m,Nat.mul_pos (prime_ok i).pos pos,store_mul i m pos,next m⟩
  intro m n pos h
  obtain ⟨k,lt,r⟩ := (next m).shrink h
  refine ⟨prime i*m,k,Nat.mul_pos (prime_ok i).pos pos,?_,lt,r⟩
  rw [store_mul i m pos]
  exact .add ..

structure Branch (p : σ → Ins σ) (i : ℕ) (s t u : σ) : Prop where
  zero : ∀ {m}, 0 < m → evalStore m i = 0 → Progress p s m 0 t m 0
  positive : ∀ {m}, 0 < m → evalStore m i ≠ 0 →
      ∃ k, 0 < k ∧ evalStore k = dec (evalStore m) i ∧ Progress p s m 0 u k 0

theorem branch_of_divide (div : Divide b (prime i)) (j : b.L → σ)
    (h : Fits b p j (fun k => if !k then t else u)) : Branch p i (j b.start) t u := by
  have q := div p j _ h
  constructor
  · intro m pos zero
    exact (q m).2 (fun d => (store_dvd i m pos).mp d zero)
  intro m pos nonzero
  have d := (store_dvd i m pos).mpr nonzero
  exact ⟨m / prime i,Nat.div_pos (Nat.le_of_dvd pos d) (prime_ok i).pos,
    store_div i m pos d,(q m).1 d⟩

theorem loop_forward (test : Branch p i s t u) (body : Sim evalStore f p u s)
    {x y : Memory} (e : Exec (.loop i f) x y) :
    ∀ {m}, 0 < m → evalStore m = x →
      ∃ k, 0 < k ∧ evalStore k = y ∧ Progress p s m 0 t k 0 := by
  generalize eq : Cmd.loop i f = cmd at e
  induction e with
  | nop | add | seq => cases eq
  | done zero =>
    cases eq
    intro m pos hx
    exact ⟨m,pos,hx,test.zero pos (by rw [hx]; exact zero)⟩
  | step nz a _ _ ih =>
    cases eq
    intro m pos hx
    obtain ⟨k,pk,hk,r⟩ := test.positive pos (by rw [hx]; exact nz)
    rw [hx] at hk
    rw [← hk] at a
    obtain ⟨l,pl,hl,q⟩ := body.out pk a
    obtain ⟨w,pw,hw,z⟩ := ih rfl pl hl
    exact ⟨w,pw,hw,r.chain (q.chain z)⟩

theorem loop_backward (test : Branch p i s t u) (body : Sim evalStore f p u s)
    {m n : ℕ} (pos : 0 < m) (e : Ends p n s m 0) :
    ∃ k l, 0 < k ∧ Exec (.loop i f) (evalStore m) (evalStore k) ∧ l < n ∧ Ends p l t k 0 := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    by_cases z : evalStore m i = 0
    · obtain ⟨k,lt,r⟩ := (test.zero pos z).shrink e
      exact ⟨m,k,pos,.done z,lt,r⟩
    obtain ⟨k,pk,hk,r⟩ := test.positive pos z
    obtain ⟨j,lt,ej⟩ := r.shrink e
    obtain ⟨l,y,pl,hb,ly,ey⟩ := body.back pk ej
    rw [hk] at hb
    have small := Nat.lt_trans ly lt
    obtain ⟨w,v,pw,hw,lv,ev⟩ := ih y small pl ey
    exact ⟨w,v,pw,.step z hb hw,Nat.lt_trans lv small,ev⟩

theorem loop_compiles (div : Divide b (prime i)) (body : Compiles evalStore f c) :
    Compiles evalStore (.loop i f) (b.join c true) := by
  intro σ p j t h
  obtain ⟨left,right⟩ := split_control b c true j t h
  have test : Branch p i (j (.inl b.start)) t (j (.inr c.start)) :=
    branch_of_divide div (j ∘ Sum.inl) left
  have done := body p (j ∘ Sum.inr) (j (.inl b.start)) right
  exact ⟨fun pos e => loop_forward test done e pos rfl,
    fun pos e => loop_backward test done pos e⟩

theorem compile_loop (a : Cmd) : ∃ b, Compiles evalStore a b := by
  induction a with
  | nop => exact ⟨skip,skip_compiles⟩
  | add i =>
    obtain ⟨b,h⟩ := multiply_block _ (prime_ge i)
    exact ⟨b,multiply_compiles h⟩
  | seq _ _ ih jh =>
    obtain ⟨b,h⟩ := ih
    obtain ⟨c,k⟩ := jh
    exact ⟨_,h.seq k⟩
  | loop i _ ih =>
    obtain ⟨b,h⟩ := divide_block _ (prime_ge i)
    obtain ⟨c,k⟩ := ih
    exact ⟨_,loop_compiles h k⟩

#print axioms compile_loop
end Bag.Reg
