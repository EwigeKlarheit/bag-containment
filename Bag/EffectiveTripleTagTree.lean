import Bag.EffectiveTripleCrown
namespace Bag.Raw.Triple
open Width
open scoped Classical
noncomputable section
variable {V : Type} {b : ℕ}

theorem row_occ (u v w i : V) : occ (row u v w) i ↔ i = u ∨ i = v ∨ i = w := by
  constructor
  · rintro ⟨j,rfl⟩
    fin_cases j <;> simp [row,vec]
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

theorem crown_one (x y z : V) : Crown (one x y z) [x,y,z] [x,y,z] 0 := by
  constructor
  · rintro i ⟨u,hu,hi⟩
    obtain rfl := List.mem_singleton.mp hu
    have e := (row_occ _ _ _ _).mp hi
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact e.imp Sum.inl.inj (Or.imp Sum.inl.inj Sum.inl.inj)
  · intro _
    let t : Tree (fun _ : Unit => occ (row (.inl x) (.inl y) (.inl z) : Atom ternary (V ⊕ Empty))) 0 :=
      ⟨(),id,fun _ => 0,fun _ => le_rfl,fun _ h => (h rfl).elim,fun _ _ _ h => (h rfl).elim⟩
    refine ⟨Unit,inferInstance,fun _ => row (.inl x) (.inl y) (.inl z),t,?_,
      fun _ _ _ => rfl,?_⟩
    · intro u
      rw [show (one x y z).body = [row (.inl x) (.inl y) (.inl z)] from rfl,List.mem_singleton]
      exact ⟨fun e => ⟨(),e.symm⟩,fun ⟨_,e⟩ => e.symm⟩
    · rintro _ ⟨i,hi,rfl⟩
      apply (row_occ _ _ _ _).mpr
      simpa using hi

theorem close_shade (w : Word b) (i j : Fin (4*b)) (e : shade w i = shade w j) :
    j.val ≤ i.val + 1 := by
  have h := congrArg Fin.val e
  unfold shade at h
  split_ifs at h <;> try simp only at h
  all_goals omega

theorem adjacent (w : Word b) (u : V) (i j : Fin (4*b)) (v : V ⊕ Aux w)
    (p : occ (line w u i) v) (q : occ (line w u j) v) :
    j.val ≤ i.val + 1 := by
  rw [line,row_occ] at p q
  rcases p with rfl|rfl|rfl <;> rcases q with e|e|e
  · exact close_shade _ _ _ (congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj e)))
  · unfold start at e; split at e <;> cases e
  · cases e
  · unfold start at e; split at e <;> cases e
  · unfold start at e
    split_ifs at e
    · omega
    · have g := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj e))
      simp only at g; omega
  · unfold start at e; split at e
    · cases e
    · have g := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj e))
      simp only at g; omega
  · cases e
  · unfold start at e; split at e
    · cases e
    · have g := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj e))
      simp only at g; omega
  · have g := Sum.inl.inj (Sum.inr.inj e)
    rw [g]; omega

theorem crown_tag (pos : 0 < b) (w : Word b) (u : V) :
    Crown (tag w u) [u] [u] (4*b) := by
  constructor
  · rintro v ⟨t,ht,hv⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    have e := (row_occ _ _ _ _).mp hv
    rcases e with e|e|e
    · cases e
    · unfold start at e; split at e
      · exact List.mem_singleton.mpr (Sum.inl.inj e)
      · cases e
    · cases e
  · intro nd
    let rt : Fin (4*b) := ⟨0,by omega⟩
    let up (i : Fin (4*b)) : Fin (4*b) := ⟨i.val-1,by omega⟩
    have step (i j : Fin (4*b)) (v) (a : occ (line w u i) v) (c : occ (line w u j) v)
        (lt : i < j) : j ≠ rt ∧ occ (line w u (up j)) v := by
      have le := adjacent w u i j v a c
      have g : up j = i := by apply Fin.ext; simp [up]; omega
      exact ⟨by intro e; rw [e] at lt; exact Nat.not_lt_zero _ lt,by rw [g]; exact a⟩
    let t : Tree (fun i => occ (line w u i)) (4*b) := {
      root := rt
      parent := up
      depth := Fin.val
      bound := fun i => i.isLt.le
      down := by
        intro i h
        have h' : i.val ≠ 0 := fun e => h (Fin.ext e)
        simp [up]; omega
      meet := by
        intro i j v e a c
        rcases lt_or_gt_of_ne e with l|l
        · exact .inr (step i j v a c l)
        · exact .inl (step j i v c a l) }
    refine ⟨Fin (4*b),inferInstance,line w u,t,fun _ => List.mem_ofFn,List.nodup_ofFn.mp nd,?_⟩
    rintro _ ⟨i,hi,rfl⟩
    obtain rfl := List.mem_singleton.mp hi
    exact ⟨1,rfl⟩

theorem single_value (x y : V) :
    Crown (hide (one (.inr ()) (.inl x) (.inl y))) [x,y] [x,y] 0 := by
  refine (crown_one _ _ _).hide ?_ ?_
  all_goals simp

theorem crown_value (pos : 0 < b) (w : Word b) (x : V) :
    Crown (value w x) [x] [x] (0 + 4*b + 1) := by
  refine Crown.hide (Crown.left (single_value _ _) (crown_tag pos _ _)
    (Has.hide (has_one _ _ _) (C:=[.inr ()]) ?_) ?_) ?_ ?_
  all_goals simp

theorem tagged (pos : 0 < b) (w : Word b) (x y z : V) :
    Crown (Open.join (one x y z) (tag w z)) [x,y,z] [x,y,z] (0 + 4*b + 1) := by
  refine Crown.adjust (Crown.left (crown_one _ _ _) (crown_tag pos _ _)
    (has_one _ _ _) ?_) ?_ ?_ le_rfl
  all_goals simp; try tauto

theorem crown_pair (pos : 0 < b) (w : Word b) (x y : V) :
    Crown (pair w x y) [x,y] [x,y] (0 + 4*b + 1) := by
  refine Crown.hide (tagged pos _ _ _ _) ?_ ?_
  all_goals simp

theorem has_pair (w : Word b) (x y : V) : Has (pair w x y) [x,y] := by
  refine Has.hide ((has_one _ _ _).left _) ?_
  simp

#print axioms crown_tag
#print axioms crown_pair
#print axioms crown_value
end
end Bag.Raw.Triple
