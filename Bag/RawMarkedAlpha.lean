import Bag.RawAlpha
import Bag.MarkedRaw

/- The main tag is added only to A edges. The strengthened order from
   RawAlpha ensures that an A edge can always use an A parent or the link. -/
namespace Bag.Raw.Marked
open scoped Classical
noncomputable section
variable {I V : Type}

theorem tag_old (a : Atom (Raw.ar (I:=I)) V) (v : V) :
    (tagAtom a).At (.inr v) ↔ a.At v := by
  rcases a with ⟨(_|S),f⟩
  · constructor
    · rintro ⟨(_|i),hi⟩
      · cases hi
      exact ⟨i,Sum.inr.inj hi⟩
    · rintro ⟨i,rfl⟩
      exact ⟨.inr i,rfl⟩
  · constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,Sum.inr.inj hi⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i,rfl⟩

theorem tag_new (a : Atom (Raw.ar (I:=I)) V) (j : Bool) :
    (tagAtom a).At (.inl j) ↔ a.sym = none ∧ j = false := by
  rcases a with ⟨(_|S),f⟩
  · constructor
    · rintro ⟨(_|i),hi⟩
      · exact ⟨rfl,(Sum.inl.inj hi).symm⟩
      · cases hi
    · rintro ⟨_,rfl⟩
      exact ⟨.inl (),rfl⟩
  · constructor
    · rintro ⟨i,hi⟩
      cases hi
    · rintro ⟨e,_⟩
      cases e

theorem tag_mem {l : Body (Raw.ar (I:=I)) V} {v : V}
    (h : Body.Uses (l.map tagAtom) (.inr v)) : Body.Uses l v := by
  obtain ⟨a,ha,hv⟩ := h
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  exact ⟨z,hz,(tag_old z v).mp hv⟩

def any (_ : Sig I) := True

theorem tag_order (q : CQ (Raw.ar (I:=I)))
    (h : Body.Guarded (fun r => r = none) (fun _ => False) q.body) :
    Open.Ordered any (tagged q) := by
  intro l a r e
  change q.body.map tagAtom = _ at e
  obtain ⟨u,t,eq,rfl,e'⟩ := List.map_eq_append_iff.mp e
  obtain ⟨z,w,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp e'
  rcases h u z w eq with root | ⟨c,hc,tag,p⟩
  · left
    rintro (j|v) hv used
    · trivial
    exact root v ((tag_old _ _).mp hv) (tag_mem used)
  right
  refine ⟨tagAtom c,List.mem_map_of_mem hc,fun _ => trivial,?_⟩
  rintro (j|v) hv used
  · have k := (tag_new z j).mp hv
    exact (tag_new c j).mpr ⟨tag k.1,k.2⟩
  · apply (tag_old c v).mpr
    exact p _ ((tag_old z v).mp hv) (.inl (tag_mem (used.resolve_right id)))

theorem order_link : Open.Ordered any (link (I:=I)) := Body.Guarded.single
theorem head_link : Open.Head any (link (I:=I)) :=
  ⟨⟨.inl false,Sum.inl⟩,[],rfl,trivial,fun j => ⟨j,rfl⟩⟩

theorem order_unary : Open.Ordered any (unary (I:=I)) := by
  intro l a r _
  left
  rintro (i|j) _ _
  · trivial
  · exact Empty.elim j

private theorem repeated (b : Atom (ar (I:=I)) (Bool ⊕ Unit)) :
    Body.Guarded any Open.Public [b,b] := by
  intro l a r e
  rcases List.append_eq_cons_iff.mp e.symm with ⟨rfl,_⟩ | ⟨u,rfl,t⟩
  · left
    rintro _ _ ⟨_,hx,_⟩
    exact False.elim (List.not_mem_nil hx)
  rcases List.append_eq_cons_iff.mp t.symm with ⟨rfl,k⟩ | ⟨w,_,k⟩
  · have ea : a = b := (List.cons.inj k).1
    subst a
    exact .inr ⟨b,List.mem_cons_self,fun _ => trivial,fun _ h _ => h⟩
  exact False.elim (List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil a r) k.symm)

theorem order_square : Open.Ordered any (square (I:=I)) :=
  repeated (I:=I) ⟨.inl true,Sum.inr⟩

variable [Fintype I] (F : Form I)
theorem order_extra : Open.Ordered any (extra (I:=I)) := Body.Guarded.single

theorem alpha_left : (left F).Alpha := by
  have root := ((order_link (I:=I)).join order_extra).join order_unary
  have h := root.join (tag_order _ (order_left F))
  exact CQ.of_order (h.closed (((head_link.join _).join _).join _))

theorem alpha_right : (right F).Alpha := by
  have root := (((order_link (I:=I)).join order_extra).join order_square).join
    (order_extra.power F.copies)
  have h := root.join (tag_order _ (order_right F))
  exact CQ.of_order (h.closed ((((head_link.join _).join _).join _).join _))

#print axioms tag_order
#print axioms alpha_left
#print axioms alpha_right
end
end Bag.Raw.Marked
