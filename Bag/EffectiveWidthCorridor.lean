import Bag.EffectiveWidthSpoke
import Bag.EffectiveWidthTwig
import Bag.EffectiveWidthPath

namespace Bag.Raw.Width
open Corridor
open scoped Classical
open Finset
noncomputable section
variable {R : Type} {a : R → Type}

theorem branch_twig (m : Layout a) (r : R) (x y z : a r)
    (cover : ∀ p : a r, p = x ∨ p = y ∨ p = z) :
    Twig (branch m r) x y z (len m.h m.b + 3) := by
  let l := m.ports r
  let n := len m.h m.b
  let I := Fin l.length
  let Y := (Open.each (rays m r) l).Y
  let p := fun i : I => l.get i
  let u : I → Fin (n+1) → Y := point (rays m r) l
  let B := Spoke.bags x y z p u
  have inj : ∀ i k j t, u i j = u k t → i = k ∧ j = t := by
    intro i k j t h
    have h' := point_separate (rays m r) l j t h
    subst k
    exact ⟨rfl,point_inj (rays m r) l i h⟩
  have port (s : Bool) :
      Sum.inl y ∈ B (.inl s) ∧ Sum.inl (if s then z else x) ∈ B (.inl s) :=
    ⟨mem_insert_of_mem (mem_insert_self _ _),
      mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr rfl))⟩
  intro side
  obtain ⟨T,rt⟩ := Spoke.tree x y z p u cover inj side
  refine ⟨Spoke.Index I n,inferInstance,B,T,Spoke.small _ _ _ _ _,?_,?_,
    rt.symm ▸ (port side).1,rt.symm ▸ (port side).2,fun s => ⟨.inl s,port s⟩⟩
  · rintro (v|⟨⟩|v)
    · rcases cover v with rfl|rfl|rfl
      · exact ⟨_,(port false).2⟩
      · exact ⟨_,(port false).1⟩
      · exact ⟨_,(port true).2⟩
    · exact ⟨.inl false,Spoke.has_hub _ _ _ _ _ _⟩
    · obtain ⟨i,j,rfl⟩ := point_all (rays m r) l v
      let k : Fin (n+2) := ⟨j.val,by omega⟩
      change ∃ d, Sum.inr (Sum.inr (u i j)) ∈ B d
      refine ⟨.inr (i,k),mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr ?_))⟩
      exact (congrArg (Spoke.endPt p u i) (var_inside j)).symm
  · intro e he
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp he
    obtain ⟨i,t,ht,rfl⟩ := (mem_each (rays m r) l g).mp hg
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    let k : Fin (n+2) := ⟨j,List.mem_range.mp hj⟩
    let ext := (Equiv.sumAssoc (a r) Unit Y) ∘ put (rays m r) l i ∘
      Sum.map (ends (.inl (l.get i)) (.inr ())) (@id (Fin (n+1)))
    have eq : ext = Spoke.endPt p u i := by
      funext w
      rcases w with (_|_)|t <;> rfl
    let a := band m.h (m.tag ⟨r,l.get i⟩)
    refine ⟨.inr (i,k),?_⟩
    intro b
    change ext ((arc a j).args b) ∈ B (.inr (i,k))
    rw [eq]
    have first : Spoke.endPt p u i (varAt n j) ∈ B (.inr (i,k)) :=
      mem_insert_of_mem (mem_insert_self _ _)
    have last : Spoke.endPt p u i (varAt n (j+1)) ∈ B (.inr (i,k)) :=
      mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr rfl))
    simp only [arc]
    split_ifs <;> first | exact first | exact last

theorem tree_corridor (m : Layout a) (q : CQ a) (x y z : ∀ r, a r)
    (k : ℕ) (h : Join q.body x y z k) (safe : q.Safe) :
    TreeWidth (Gadget.expand (branch m) q).body 2 :=
  twig_expand (branch m) q x y z k _ h safe (fun r => branch_twig m r _ _ _ (h.1 r))

theorem path_corridor [Fintype R] (m : Layout a) :
    ∃ c, ∀ (q : CQ a) (k : ℕ), Width.Path q.body k →
      Width.Path (Gadget.expand (branch m) q).body (k+c) :=
  path_fixed (branch m)

#print axioms branch_twig
#print axioms tree_corridor
#print axioms path_corridor
end
end Bag.Raw.Width
