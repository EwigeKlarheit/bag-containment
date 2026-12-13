import Bag.Tape
namespace Bag

open Start
variable {σ Ω : Type*}

namespace Ins
def action : Ins σ → Bool → Action
  | .add₂ _,_ => .inc₂
  | .add₃ _,_ => .inc₃
  | .test₂ _ _,true => .dec₂
  | .test₃ _ _,true => .dec₃
  | _,_ => .stay

def dest (s : σ) : Ins σ → Bool → σ
  | .halt,_ => s
  | .stay d,_ | .add₂ d,_ | .add₃ d,_ => d
  | .test₂ d k,j | .test₃ d k,j => if j then k else d

def pick : Ins σ → ℕ → ℕ → Bool
  | .test₂ _ _,u,v => decide (code u v % 2 = 0)
  | .test₃ _ _,u,v => decide (code u v % 3 = 0)
  | _,_,_ => false
end Ins

theorem Fires.select {op : Ins σ} {u v w t d} (h : Fires op u v d w t) (s : σ) :
    op.dest s (op.pick u v) = d ∧ Shifted (op.action (op.pick u v)) u v w t := by
  cases h with
  | hold d u v | plus₂ d u v | plus₃ d u v =>
    exact ⟨rfl,u,v,by simp [Ins.action,Action.u₀,Action.v₀,Action.u₁,Action.v₁,Nat.add_comm]⟩
  | empty₂ d k v =>
    simp only [Ins.pick,two_residue]; exact ⟨rfl,0,v,by simp [Ins.action,Action.u₀,Action.v₀,Action.u₁,Action.v₁]⟩
  | empty₃ d k u =>
    simp only [Ins.pick,three_residue]; exact ⟨rfl,u,0,by simp [Ins.action,Action.u₀,Action.v₀,Action.u₁,Action.v₁]⟩
  | minus₂ d k u v =>
    simp [Ins.pick,two_residue,Ins.dest]
    exact ⟨w,v,by simp [Ins.action,Action.u₀,Action.v₀,Action.u₁,Action.v₁,Nat.add_comm]⟩
  | minus₃ d k u v =>
    simp [Ins.pick,three_residue,Ins.dest]
    exact ⟨u,t,by simp [Ins.action,Action.u₀,Action.v₀,Action.u₁,Action.v₁,Nat.add_comm]⟩

namespace Rank
variable {prog : σ → Ins σ} {c : Clock Ω} {r : Run prog} {n : ℕ}

/-- The finite word of configurations encoded as sets of coordinates.
    A layer may overlap another layer if their residue tests agree. -/
structure Orbit (c : Clock Ω) (r : Run prog) (n : ℕ) where
  layer : ℕ → Finset Ω
  tags : ∀ t < n, ∀ p : ℕ, 2 ≤ p → p ≤ 3 → ∀ j x, x ∈ layer t → x ∈ c.D p j →
    code (r.u t) (r.v t) % p = j.val
  follows : ∀ t < n, ∀ a, Shifted a (r.u t) (r.v t) (r.u (t+1)) (r.v (t+1)) →
    ∀ z, ∀ x ∈ layer t, c.G a z x ∈ layer (t+1)
  sep : ∀ t < n, ∀ k < n, ∀ a, ∀ x ∈ layer t, ∀ y ∈ layer k,
    c.G a false x ≠ c.G a true y

namespace Orbit
variable (o : Orbit c r n) [DecidableEq Ω] [Fintype Ω]

noncomputable def xset (s : σ) : Finset Ω := by
  classical
  exact Finset.univ.filter fun x => ∃ t ≤ n, r.pc t = s ∧ x ∈ o.layer t

noncomputable def yset (s : σ) (j : Bool) : Finset Ω := by
  classical
  exact Finset.univ.filter fun x =>
    ∃ t < n, r.pc t = s ∧ (prog s).pick (r.u t) (r.v t) = j ∧ x ∈ o.layer t

noncomputable def tape : Tape σ Ω where
  X := o.xset
  Y := o.yset
  R s j z := (o.yset s j).image (c.G ((prog s).action j) z)

theorem in_X {x : Ω} {s : σ} :
    x ∈ o.xset s ↔ ∃ t ≤ n, r.pc t = s ∧ x ∈ o.layer t := by
  classical
  simp [xset]

theorem in_Y {x : Ω} {s : σ} {j : Bool} :
    x ∈ o.yset s j ↔ ∃ t < n, r.pc t = s ∧ (prog s).pick (r.u t) (r.v t) = j ∧ x ∈ o.layer t := by
  classical
  simp [yset]

variable (h : ∀ t < n, r.fires t) (stop : prog (r.pc n) = .halt)
include h in
theorem send (s : σ) (j : Bool) :
    o.tape.Send c s j ((prog s).action j) ((prog s).dest s j) := by
  constructor
  · intro z x hx; exact Finset.mem_image_of_mem _ hx
  · intro z v hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨t,lt,eq,pick,xt⟩ := o.in_Y.mp hx
    have port := Fires.select (h t lt) s
    rw [eq,pick] at port
    exact o.in_X.mpr ⟨t+1,lt,port.1.symm,o.follows t lt _ port.2 z x xt⟩
  · intro u hu hv
    obtain ⟨x,hx,hxu⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,hyu⟩ := Finset.mem_image.mp hv
    obtain ⟨t,lt,_,_,xt⟩ := o.in_Y.mp hx
    obtain ⟨k,lk,_,_,yk⟩ := o.in_Y.mp hy
    exact o.sep t lt k lk _ x xt y yk (hxu.trans hyu.symm)

include stop in
theorem cover {s : σ} (active : prog s ≠ .halt) {x : Ω} (hx : x ∈ o.xset s) :
    ∃ t < n, r.pc t = s ∧ x ∈ o.layer t := by
  obtain ⟨t,ht,eq,xt⟩ := o.in_X.mp hx
  exact ⟨t,lt_of_le_of_ne ht (fun e => active (by rw [← eq,e,stop])),eq,xt⟩

include stop in
theorem direct {s : σ} (active : prog s ≠ .halt) (pick : ∀ u v, (prog s).pick u v = false) :
    o.tape.X s ⊆ o.tape.Y s false := by
  intro x hx
  obtain ⟨t,lt,eq,xt⟩ := o.cover stop active hx
  exact o.in_Y.mpr ⟨t,lt,eq,pick _ _,xt⟩

include stop in
theorem guard {s d k : σ} {a : Action} {p : ℕ}
    (active : prog s ≠ .halt) (lo : 2 ≤ p) (hi : p ≤ 3)
    (pick : ∀ u v, (prog s).pick u v = decide (code u v % p = 0))
    (stay : o.tape.Send c s false .stay d)
    (act : o.tape.Send c s true a k) : o.tape.Guard c s a d k p := by
  refine ⟨stay,act,?_,?_,?_⟩
  · intro x hx
    obtain ⟨t,lt,eq,xt⟩ := o.cover stop active hx
    apply Finset.mem_union.mpr
    cases h : (prog s).pick (r.u t) (r.v t) with
    | false => exact .inl (o.in_Y.mpr ⟨t,lt,eq,h,xt⟩)
    | true => exact .inr (o.in_Y.mpr ⟨t,lt,eq,h,xt⟩)
  · intro j z x hx test
    obtain ⟨t,lt,_,sel,xt⟩ := o.in_Y.mp hx
    rw [pick,o.tags t lt p lo hi j x xt test,z] at sel
    simp at sel
  · intro j nz x hx test
    obtain ⟨t,lt,_,sel,xt⟩ := o.in_Y.mp hx
    rw [pick,o.tags t lt p lo hi j x xt test] at sel
    simp [nz] at sel

include h stop in
theorem fits (s : σ) : o.tape.Fits c s (prog s) := by
  have f := o.send h s false
  have b := o.send h s true
  cases eq : prog s with
  | halt => trivial
  | stay d | add₂ d | add₃ d =>
    rw [eq] at f
    exact ⟨f,o.direct stop (by rw [eq]; simp) (by rw [eq]; intros; rfl)⟩
  | test₂ d k =>
    rw [eq] at f b
    exact o.guard stop (p:=2) (a:=.dec₂) (by rw [eq]; simp) (by decide) (by decide)
      (by rw [eq]; intros; rfl) f b
  | test₃ d k =>
    rw [eq] at f b
    exact o.guard stop (p:=3) (a:=.dec₃) (by rw [eq]; simp) (by decide) (by decide)
      (by rw [eq]; intros; rfl) f b

variable [Fintype σ] {B : ℝ} {W : Finset Ω}
include h stop in
theorem realized (K : Type*) [DivisionRing K] (ok : c.Ok B)
    (start : W ⊆ c.Z) (first : ∀ x ∈ W, c.shift 1 x ∈ o.layer 0) :
    ∃ v : Values σ (Space K Ω),
      (v.penalty prog).val ≤ 960*B ∧ (W.card:ℝ) ≤ v.signal (r.pc 0) := by
  refine ⟨o.tape.values c K,o.tape.total c K ok (o.fits h stop),?_⟩
  exact o.tape.large c K start (fun x hx =>
    o.in_X.mpr ⟨0,Nat.zero_le _,rfl,first x hx⟩)

#print axioms realized

end Orbit
end Rank
end Bag
