import Bag.EffectivePaint
import Bag.EffectiveEngrave

namespace Bag.Raw.Corridor
open scoped Classical
noncomputable section
variable {V R : Type} {a : R → Type} {n h b : ℕ}

def bottom (nn : 2 ≤ n) : Shade n :=
  ⟨0,0,by decide,by omega,by simp,by simp,by simp,by omega⟩

def top (nn : 2 ≤ n) : Shade n :=
  ⟨n+2,4,by decide,le_rfl,by simp,by simp,by omega,by simp⟩

def Work (P : Path n) :=
  (∀ i, i ≤ n+2 → i ≤ 3 → P.lvl i < 3) ∧
  (∀ i, i ≤ n+2 → n+2 ≤ i+3 → 1 < P.lvl i)

theorem work_band (hh : 0 < h) (j : Fin (b+1)) : Work (band h j) := by
  have t := j.isLt
  constructor <;> intro i hi u <;> simp only [band,level,len] at * <;>
    split_ifs <;> first | contradiction | omega

def tint (nn : 2 ≤ n) (P : Path n) (w : Work P) : Bool ⊕ Fin (n+1) → Shade n
  | .inl false => bottom nn
  | .inl true => top nn
  | .inr i =>
    let e := P.inside i i.isLt
    ⟨i.val+1,P.lvl (i.val+1),by omega,by omega,by omega,by omega,
      w.1 _ (by omega),w.2 _ (by omega)⟩

variable (nn : 2 ≤ n) (P : Path n) (w : Work P)

theorem tint_eq (i : ℕ) (hi : i ≤ n+2) :
    (tint nn P w (varAt n i)).r = i ∧ (tint nn P w (varAt n i)).l = P.lvl i := by
  by_cases z : i = 0
  · subst i; simp [tint,bottom,P.first]
  by_cases t : i = n+2
  · subst i; simp [tint,top,P.last]
  simp [varAt,z,show i < n+2 by omega,tint,show i-1+1=i by omega]

theorem rank_det (x y : Bool ⊕ Fin (n+1))
    (h : (tint nn P w x).r = (tint nn P w y).r) : x = y := by
  rcases x with (_|_)|x <;> rcases y with (_|_)|y <;>
    simp [tint,top,bottom] at h ⊢ <;> omega

theorem arm_art : Painted (tint nn P w) (arm P).body := by
  let s := tint nn P w
  have pairs (i : ℕ) (hi : i < n+2) :
      let a := arc P i
      ((s (a.args false)).r = i ∧ (s (a.args true)).r = i+1 ∨
       (s (a.args true)).r = i ∧ (s (a.args false)).r = i+1) ∧
       (s (a.args true)).l = (s (a.args false)).l + 1 := by
    obtain ⟨x,x'⟩ := tint_eq nn P w i (by omega)
    obtain ⟨y,y'⟩ := tint_eq nn P w (i+1) hi
    have u := P.slope i hi
    by_cases a : P.lvl i < P.lvl (i+1) <;> simp [arc,s,a,x,x',y,y'] <;> omega
  refine ⟨?_,?_,?_,fun _ _ _ _ _ _ _ _ e => rank_det nn P w _ _ e⟩
  · change ((List.range (n+2)).map (arc P)).Nodup
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj e
    have x := (pairs i (List.mem_range.mp hi)).1
    have y := (pairs j (List.mem_range.mp hj)).1
    rw [e] at x
    omega
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact (pairs i (List.mem_range.mp hi)).2
  · intro a ha d
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have x := (pairs i (List.mem_range.mp hi)).1
    change (s _).r + 1 = (s _).r ∨ (s _).r + 1 = (s _).r
    cases d <;> simp only [Bool.not_false,Bool.not_true] <;> omega

def both (nn : 2 ≤ n) : V ⊕ Unit → Shade n :=
  Sum.elim (fun _ => bottom nn) (fun _ => top nn)

include w in
theorem paint_ray (v : V) :
    Art (both nn)
      (Gadget.wire (arm P) (ends (.inl v) (.inr ()))) := by
  let t := Sum.elim (both (V:=V) nn) (fun i => tint nn P w (.inr i))
  have inj : Function.Injective (ends (Sum.inl v) (.inr ())) := by
    rintro (_|_) (_|_) eq <;> first | rfl | cases eq
  exact ⟨_,(arm_art nn P w).rename t _ (Sum.map_injective.mpr ⟨inj, Function.injective_id⟩)
    (by rintro ((_ | _)|_) <;> rfl)⟩

theorem two_len (t u : ℕ) : 2 ≤ len t u := by unfold len; omega

open Bag.Effective.Flat in
theorem paint_branch (m : Layout a) (hh : 0 < m.h) (t : Atom a V) :
    Art (fun _ : V => bottom (n:=len m.h m.b) (two_len _ _))
      (Gadget.wire (branch m t.sym) t.args) := by
  rw [branch,wire_center,wire_all]
  apply Art.center (l:=fun _ => top (two_len _ _))
  apply Art.each
  · intro i
    rw [rays,wire_ray]
    exact paint_ray _ _ (work_band hh _) _
  · rintro (v|⟨⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem paint_expand (m : Layout a) (hh : 0 < m.h) (q : CQ a) :
    ∃ s : (Gadget.expand (branch m) q).V → Shade (len m.h m.b),
      Painted s (Gadget.expand (branch m) q).body := by
  obtain ⟨y,hy⟩ := Art.each (fun t : Atom a q.V => Gadget.wire (branch m t.sym) t.args)
    q.body (paint_branch m hh) (fun _ => Or.inl rfl)
  exact ⟨Sum.elim (fun _ => bottom (two_len m.h m.b)) y,hy⟩

#print axioms paint_expand
#print axioms work_band
#print axioms arm_art
#print axioms paint_ray
end
end Bag.Raw.Corridor
