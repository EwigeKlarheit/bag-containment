import Bag.EffectiveSelector

namespace Bag.Effective.Sel
open Raw
noncomputable section
variable {R A : Type} {a : R → Type} {q p : CQ a} {t b : A}

private theorem copy_safe (h : q.Safe) : (copy t b q).Safe := by
  intro y
  obtain ⟨x,hx,i,hi⟩ := h y
  exact ⟨extend t b x,List.mem_map_of_mem hx,Sum.inr i,congrArg Sum.inr hi⟩

private theorem all_positive [Fintype A] (f : Open (ar a) A) : f.close.Positive := by
  intro u _
  rcases u.sym with (_|_)|x
  · exact ⟨false⟩
  · exact ⟨()⟩
  · exact ⟨Sum.inl false⟩

private theorem safe_common (hq : q.Safe) (hp : p.Safe) : (common q p t b).Safe := by
  have hg : (gate (a:=a) t b).Safe := fun y => Empty.elim y
  exact (hg.join (copy_safe hp)).join (copy_safe hq)

private theorem safe_weight : (weight (a:=a) t).Safe := fun y => Empty.elim y

private def Used (f : Open (ar a) A) (x : A) := Body.Uses f.body (Sum.inl x)

private theorem Used.left {f : Open (ar a) A} {x : A} (h : Used f x) (g : Open (ar a) A) :
    Used (f.join g) x :=
  ((Body.Uses.rename h (Sum.map id (@Sum.inl f.Y g.Y)))).left _

private theorem Used.right {g : Open (ar a) A} {x : A} (h : Used g x) (f : Open (ar a) A) :
    Used (f.join g) x :=
  ((Body.Uses.rename h (Sum.map id (@Sum.inr f.Y g.Y)))).right _

private theorem used_gate (i : Bool) :
    Used (gate (a:=a) t b) (Marked.two t b i) :=
  ⟨⟨.inl false,Sum.inl ∘ Marked.two t b⟩,List.mem_cons_self,i,rfl⟩

private theorem used_weight : Used (weight (a:=a) t) t :=
  ⟨⟨.inl true,fun _ => Sum.inl t⟩,List.mem_cons_self,(),rfl⟩

theorem syntactic (hq : q.Safe) (hp : p.Safe) :
    (Q q p).Safe ∧ (P' q p).Safe ∧ (Q q p).Positive ∧ (P' q p).Positive := by
  refine ⟨?_,?_,all_positive _,all_positive _⟩
  · apply Open.Safe.close
    · exact ((safe_common hq hp).join safe_weight).join (copy_safe hq)
    · intro x
      have e := used_gate (a:=a) (t:=false) (b:=true) x
      have h : Marked.two false true x = x := by cases x <;> rfl
      rw [h] at e
      exact (((e.left _).left _).left _).left _
  · apply Open.Safe.close
    · exact (((safe_common hq hp).join safe_weight).join (copy_safe hp)).join
        ((copy_safe hq).power 2)
    · rintro (_|x)
      · exact (((used_weight (a:=a) (t:=(none : Option Bool))).right _).left _).left _
      · have e := used_gate (a:=a) (t:=some false) (b:=some true) x
        have h : Marked.two (some false) (some true) x = some x := by cases x <;> rfl
        rw [h] at e
        exact ((((e.left _).left _).left _).left _).left _

#print axioms syntactic
end
end Bag.Effective.Sel
