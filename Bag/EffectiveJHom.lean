import Bag.EffectiveJColor

namespace Bag.Effective.J
open Raw Corridor
open scoped Classical
noncomputable section
variable {A B : Type}

theorem lock (a : Arc A) : Lock (piece a) (fun x => x (a.args false) = x (a.args true)) := by
  intro x y e
  let f := Sum.elim x y ∘ Sum.map a.args id ∘ ports
  have h {i j} (p : (i,j) ∈ links) : f i = f j :=
    e _ (List.mem_map_of_mem (List.mem_map_of_mem p))
  have m := pigment f (fun i j t => ((edges _ _).mp t).elim h (fun p => (h p).symm))
  refine ⟨(m 3).symm,?_⟩
  intro c hc i
  have k := m i.val
  simp only [f,Function.comp_apply,tab] at k
  exact k.trans (hc _)

theorem locked (q : CQ binary) (h : Connected q.body) : Connected (decorate q).body := by
  obtain ⟨⟨v⟩,connect⟩ := h
  refine ⟨⟨.inl v⟩,?_⟩
  intro f hf
  have e : Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) = f := by funext i; cases i <;> rfl
  rw [← e] at hf
  have all := lock_each piece q.body (fun a x => x (a.args false) = x (a.args true))
    lock _ _ hf
  have eq (i : q.V) := connect _ all.1 i v
  have same (i : (decorate q).V) : f i = f (.inl v) := by
    rcases i with i|i
    · exact eq i
    · exact all.2 _ eq i
  exact fun x y => (same x).trans (same y).symm

structure Bright (q : CQ binary) : Prop where
  safe : q.Safe
  connected : Connected q.body
  good : ∃ c : q.V → Fin 4, Color q.body c
  bad : ¬ ∃ c : q.V → Fin 3, Color q.body c

theorem bright {g : ℕ} (q : CQ binary) (h : Shape g q) : Bright (decorate q) := by
  obtain ⟨i⟩ := h.weak.1
  obtain ⟨a,ha,_⟩ := h.safe i
  have ne := h.loopless (a.args true)
  refine ⟨Connected.safe (locked q h.weak) ?_,locked q h.weak,fourable q,
    exact_four q (List.ne_nil_of_mem ha)⟩
  exact ⟨.inl (a.args false),.inl (a.args true),fun e => ne ⟨a,ha,Sum.inl.inj e,rfl⟩⟩

def frame (q : CQ binary) (h : Bright q) : Graph q.V where
  edge x y := directed q.body x y ∨ directed q.body y x
  swap _ _ := Or.symm
  irref x e := by
    obtain ⟨c,hc⟩ := h.good
    obtain ⟨a,ha,ex,ey⟩ := e.elim id id
    exact hc a ha (congrArg c (ex.trans ey.symm))

def Hom (g : Graph A) (t : Graph B) (f : A → B) :=
  ∀ i j, g.edge i j → t.edge (f i) (f j)

def homs [Fintype A] [Fintype B] (g : Graph A) (t : Graph B) :=
  Fintype.card {f : A → B // Hom g t f}

theorem hom_count (q : CQ binary) (h : Bright q) [Fintype B] (t : Graph B) :
    homs (frame q h) t = q.eval (table t) := by
  let good (f : q.V → B) := ∀ a ∈ q.body, t.edge (f (a.args false)) (f (a.args true))
  have wt (f : q.V → B) : Body.wt q.body (table t) f = if good f then 1 else 0 := by
    convert bool_prod q.body (fun a => t.edge (f (a.args false)) (f (a.args true))) using 1
  unfold homs CQ.eval
  rw [Fintype.card_eq_sum_ones]
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro f hf
    rw [wt]
    apply if_neg
    intro e
    refine hf ⟨⟨f,?_⟩,rfl⟩
    intro i j hij
    rcases hij with ⟨a,ha,rfl,rfl⟩|⟨a,ha,rfl,rfl⟩
    · exact e a ha
    · exact t.swap _ _ (e a ha)
  · intro f
    rw [wt]
    exact (if_pos (show good f.val from fun a ha => f.property _ _ (.inl ⟨a,ha,rfl,rfl⟩))).symm

#print axioms bright
#print axioms hom_count
end
end Bag.Effective.J
