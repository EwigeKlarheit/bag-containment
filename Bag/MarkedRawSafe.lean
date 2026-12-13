import Bag.MarkedRaw

/- Coverage of all private and public variables of the marked queries. -/
namespace Bag.Raw.Marked
open Form Finset
open scoped Classical
noncomputable section
variable {I : Type} {q : CQ (Raw.ar (I:=I))}

theorem safe_tagged (ok : q.Safe) : (tagged q).Safe := by
  intro y
  obtain ⟨a,ha,i,rfl⟩ := ok y
  refine ⟨tagAtom a,List.mem_map_of_mem ha,?_⟩
  rcases a with ⟨_|S,f⟩
  · exact ⟨Sum.inr i,rfl⟩
  · exact ⟨i,rfl⟩

theorem positive_tagged (ok : q.Positive) : (tagged q).Positive := by
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  rcases z with ⟨_|S,f⟩
  · exact ⟨Sum.inl ()⟩
  · exact ok _ hz

theorem total_link : (link (I:=I)).Total := by
  intro t
  exact ⟨⟨.inl false,Sum.inl⟩,List.mem_cons_self,t,rfl⟩

theorem safe_link : (link (I:=I)).Safe := fun v => Empty.elim v
theorem safe_unary : (unary (I:=I)).Safe := fun v => Empty.elim v
theorem safe_square : (square (I:=I)).Safe := by
  intro r
  exact ⟨⟨.inl true,Sum.inr⟩,List.mem_cons_self,r,rfl⟩

theorem positive_link : (link (I:=I)).Positive := by
  intro a ha
  have eq : a = ⟨.inl false,Sum.inl⟩ := List.mem_singleton.mp ha
  subst a; exact ⟨false⟩

theorem positive_unary : (unary (I:=I)).Positive := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact ⟨()⟩
  have e := List.mem_singleton.mp ha
  subst a; exact ⟨()⟩

theorem positive_square : (square (I:=I)).Positive := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact ⟨()⟩
  have e := List.mem_singleton.mp ha
  subst a; exact ⟨()⟩

variable [Fintype I] (F : Form I)

theorem safe_extra : (extra (I:=I)).Safe := by
  intro y
  exact ⟨⟨.inr none,Sum.elim (fun _ => Sum.inl true) Sum.inr⟩,List.mem_cons_self,Sum.inr y,rfl⟩

theorem positive_extra : (extra (I:=I)).Positive := by
  intro a ha
  have eq : a = ⟨.inr none,Sum.elim (fun _ => Sum.inl true) Sum.inr⟩ := List.mem_singleton.mp ha
  subst a; exact ⟨Sum.inl ()⟩

theorem safe_left : (left F).Safe :=
  (((safe_link.join safe_extra).join safe_unary).join (safe_tagged (Raw.safe_left F))).close
    (((total_link.join _).join _).join _)

theorem safe_right : (right F).Safe :=
  ((((safe_link.join safe_extra).join safe_square).join (safe_extra.power F.copies)).join
    (safe_tagged (Raw.safe_right F))).close ((((total_link.join _).join _).join _).join _)

variable [Nonempty I]

theorem positive_left (h : ∀ S ∈ F.pos, S ≠ ∅) : (left F).Positive :=
  ((positive_link.join positive_extra).join positive_unary).join (positive_tagged (Raw.positive_left F h))

theorem positive_right (h : ∀ S ∈ F.pos, S ≠ ∅) : (right F).Positive :=
  (((positive_link.join positive_extra).join positive_square).join (positive_extra.power F.copies)).join
    (positive_tagged (Raw.positive_right F h))

#print axioms safe_left
#print axioms safe_right
#print axioms positive_left
#print axioms positive_right
end
end Bag.Raw.Marked
