import Bag.EffectiveTripleClean
import Bag.EffectiveWidthJoin

/- Rooted gluing for full atoms, including shared pairs. Both ends of
   the new edge contain the whole intersection. Without this condition
   an arbitrary rerooting at a prescribed interface would be unsound. -/
namespace Bag.Raw.Triple
open Width
open scoped Classical
noncomputable section
variable {I J V W : Type} {k h : ℕ}

theorem graft {A : I → V → Prop} {B : J → V → Prop}
    (s : Tree A k) (t : Tree B h) (p : I)
    (cross : ∀ i j v, A i v → B j v → A p v ∧ B t.root v) :
    ∃ r : Tree (Sum.elim A B) (k+h+1), r.root = .inl s.root := by
  let up : I ⊕ J → I ⊕ J := Sum.elim (Sum.inl ∘ s.parent)
    (fun j => if j = t.root then .inl p else .inr (t.parent j))
  let depth : I ⊕ J → ℕ := Sum.elim s.depth (fun j => k + 1 + t.depth j)
  let rt : I ⊕ J := .inl s.root
  have rise (j : J) (v : V) (n : j ≠ t.root) (e : B (t.parent j) v) :
      (Sum.inr j : I ⊕ J) ≠ rt ∧ Sum.elim A B (up (.inr j)) v := by
    refine ⟨by simp [rt],?_⟩; simp [up,n,e]
  have through (i : I) (j : J) (v : V) (a : A i v) (b : B j v) :
      (Sum.inr j : I ⊕ J) ≠ rt ∧ Sum.elim A B (up (.inr j)) v := by
    obtain ⟨l,r⟩ := cross i j v a b
    by_cases n : j = t.root
    · exact ⟨by simp [rt],by simp [up,n,l]⟩
    exact rise j _ n ((t.meet j t.root _ n b r).resolve_right (fun e => e.1 rfl)).2
  refine ⟨⟨rt,up,depth,?_,?_,?_⟩,rfl⟩
  · rintro (i|j)
    · have := s.bound i; simp [depth]; omega
    · have := t.bound j; simp [depth]; omega
  · rintro (i|j) n
    · exact s.down i (fun e => n (congrArg Sum.inl e))
    · by_cases e : j = t.root
      · have := s.bound p; simp [depth,up,e]; omega
      · have := t.down j e; simp [depth,up,e,this]
  · rintro (i|i) (j|j) v n a b
    · exact (s.meet i j v (fun e => n (congrArg Sum.inl e)) a b).imp
        (fun x => ⟨fun e => x.1 (Sum.inl.inj e),x.2⟩)
        (fun x => ⟨fun e => x.1 (Sum.inl.inj e),x.2⟩)
    · exact .inr (through _ _ _ a b)
    · exact .inl (through _ _ _ b a)
    · exact (t.meet i j v (fun e => n (congrArg Sum.inr e)) a b).imp
        (fun x => rise _ _ x.1 x.2) (fun x => rise _ _ x.1 x.2)

def Rose (l : Body ternary V) (root : V → Prop) (k : ℕ) :=
  l.Nodup → ∃ (I : Type) (_ : Finite I) (f : I → Atom ternary V)
    (t : Tree (fun i => occ (f i)) k), (∀ u, u ∈ l ↔ ∃ i, f i = u) ∧
      Function.Injective f ∧ ∀ v, root v → occ (f t.root) v

variable {l r : Body ternary V} {A B : V → Prop}

theorem Rose.rename {f : V → W} {C : W → Prop}
    (p : Rose l A k) (inj : Function.Injective f)
    (cov : ∀ w, C w → ∃ v, A v ∧ f v = w) : Rose (l.map (Atom.rename f)) C k := by
  intro nd
  obtain ⟨I,fin,g,t,mem,uniq,top⟩ := p (List.Nodup.of_map _ nd)
  obtain ⟨u,e⟩ := t.rename f inj
  refine ⟨I,fin,_,u,?_,(Triple.rename_inj f inj).comp uniq,?_⟩
  · intro a
    constructor
    · intro ha
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
      obtain ⟨i,rfl⟩ := (mem v).mp hv
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact List.mem_map_of_mem ((mem _).mpr ⟨i,rfl⟩)
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := cov w hw
    rw [e]
    exact occ_map (top v hv)

theorem Rose.join (p : Rose l A k) (q : Rose r B h) {u : Atom ternary V} (hu : u ∈ l)
    (share : ∀ v, Body.Uses l v → Body.Uses r v → occ u v ∧ B v) :
    Rose (l++r) A (k+h+1) := by
  intro nd
  obtain ⟨d,g,ne⟩ := List.nodup_append.mp nd
  obtain ⟨I,fin,f,t,mem,uniq,top⟩ := p d
  obtain ⟨J,fin',f',t',mem',uniq',top'⟩ := q g
  obtain ⟨i,rfl⟩ := (mem _).mp hu
  have lm (j : I) := (mem _).mpr ⟨j,rfl⟩
  have rm (j : J) := (mem' _).mpr ⟨j,rfl⟩
  have pair := graft t t' i (by
    intro a b v ha hb
    obtain ⟨x,y⟩ := share v ⟨_,lm a,ha⟩ ⟨_,rm b,hb⟩
    exact ⟨x,top' v y⟩)
  have hfg : Sum.elim (fun i => occ (f i)) (fun j => occ (f' j)) =
      fun i => occ (Sum.elim f f' i) := by funext i; cases i <;> rfl
  rw [hfg] at pair
  obtain ⟨s,root⟩ := pair
  refine ⟨I ⊕ J,inferInstance,Sum.elim f f',s,?_,?_,?_⟩
  · intro v
    rw [List.mem_append,mem,mem']
    constructor
    · rintro (⟨j,hj⟩|⟨j,hj⟩)
      · exact ⟨.inl j,hj⟩
      · exact ⟨.inr j,hj⟩
    · rintro ⟨j,hj⟩
      cases j with
      | inl j => exact .inl ⟨j,hj⟩
      | inr j => exact .inr ⟨j,hj⟩
  · rintro (j|j) (a|a) e
    · exact congrArg Sum.inl (uniq e)
    · exact (ne _ (lm j) _ (rm a) e).elim
    · exact (ne _ (lm a) _ (rm j) e.symm).elim
    · exact congrArg Sum.inr (uniq' e)
  · rw [root]; exact top

theorem Rose.flip (p : Rose (l++r) A k) : Rose (r++l) A k := by
  intro nd
  obtain ⟨I,fin,f,t,mem,uniq,top⟩ := p (nd.perm List.perm_append_comm)
  refine ⟨I,fin,f,t,?_,uniq,top⟩
  intro u; rw [← mem,List.mem_append,List.mem_append,or_comm]

#print axioms graft
#print axioms Rose.join
end
end Bag.Raw.Triple
