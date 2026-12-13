import Bag.EffectiveLayout

/- Serialized drawings of the elementary arms, using local vertex numbers.
   Marker zero names the common center in a partially drawn star; original
   variables are shifted by one. The center is then bound privately. -/
namespace Bag.Effective.Flat
open Raw Corridor Encodable
noncomputable section
variable {V : Type}

def unitMark : Names Unit where
  seq := [()]
  nd := by simp
  all := by simp
  tag := fun _ => 0
  inj := fun _ _ _ => rfl

def front (x : Names V) : Names (V ⊕ Unit) where
  seq := .inr () :: x.seq.map Sum.inl
  nd := List.nodup_cons.mpr ⟨by simp,x.nd.map Sum.inl_injective⟩
  all := by
    rintro (v|⟨⟩)
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (x.all _))
    · exact List.mem_cons_self
  tag := Sum.elim (Nat.succ ∘ x.tag) (fun _ => 0)
  inj := by
    rintro (v|⟨⟩) (w|⟨⟩) h
    · exact congrArg Sum.inl (x.inj (Nat.succ.inj h))
    · cases h
    · cases h
    · rfl

def seqn (k : ℕ) : Names (Fin k) where
  seq := List.finRange k
  nd := List.nodup_finRange k
  all := List.mem_finRange
  tag := Fin.val
  inj := Fin.val_injective

theorem seqn_names (k : ℕ) : names (seqn k) = List.range k := by
  unfold names seqn
  apply List.ext_getElem <;> simp

def tone (h b j k : ℕ) :=
  if k = 0 then 0 else if len h b + 2 ≤ k then 4 else
  if k ≤ 2*(h+j)+2 then 1+(k+1)%2 else 2+k%2

def loc (n u i : ℕ) : Term :=
  if i = 0 then .inl (u+1) else if i < n+2 then .inr (i-1) else .inl 0

def stroke (h b j u i : ℕ) : Atom Term :=
  let f := loc (len h b) u
  (0,if tone h b j i < tone h b j (i+1) then [f i,f (i+1)] else [f (i+1),f i])

def draw (h b j u : ℕ) : Piece :=
  (List.range (len h b + 1),(List.range (len h b + 2)).map (stroke h b j u))

theorem loc_eq (x : Names V) (n : ℕ) (u : V) (i : ℕ) :
    Sum.map (front x).tag (seqn (n+1)).tag
      (Sum.map (ends (Sum.inl u) (.inr ())) id (varAt n i)) = loc n (x.tag u) i := by
  unfold loc varAt
  split_ifs <;> rfl

theorem stroke_eq (x : Names V) (h b : ℕ) (j : Fin (b+1)) (u : V) (i : ℕ) :
    stamp bin (Sum.map (front x).tag (seqn (len h b+1)).tag)
      ((arc (band h j) i).rename (Sum.map (ends (Sum.inl u) (.inr ())) id)) =
    stroke h b j.val (x.tag u) i := by
  have lv : (band h j).lvl = tone h b j.val := rfl
  simp only [stroke,stamp,Atom.rename,arc,lv,bin,List.map_cons,List.map_nil,
    Function.comp_apply]
  by_cases hl : tone h b j.val i < tone h b j.val (i+1) <;>
    simp only [hl, ↓reduceIte, Bool.false_eq_true, loc_eq]

theorem prints_draw (x : Names V) (h b : ℕ) (j : Fin (b+1)) (u : V) :
    prints bin (front x)
      (Gadget.wire (arm (band h j)) (ends (Sum.inl u) (.inr ())))
      (draw h b j.val (x.tag u)) := by
  refine ⟨seqn _,?_⟩
  simp only [Gadget.wire,arm,draw,seqn_names,List.map_map]
  congr 1
  exact List.map_congr_left (fun i _ => (stroke_eq x h b j u i).symm)

def hide : Term → Term
  | .inl 0 => .inr (inLeft 0)
  | .inl (n+1) => .inl n
  | .inr j => .inr (inRight j)

def bury (p : Piece) : Piece := (merge [0] p.1,recolor hide p.2)

theorem prints.bury {x : Names V} {q : Open binary (V ⊕ Unit)} {p : Piece}
    (hp : prints bin (front x) q p) :
    prints bin x (Corridor.center q) (Flat.bury p) := by
  obtain ⟨y,rfl⟩ := hp
  refine ⟨plus unitMark y,?_⟩
  simp only [Flat.bury,Corridor.center,recolor,List.map_map]
  refine Prod.ext ?_ ?_
  · exact (plus_names unitMark y).symm
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply,stamp,Atom.rename,List.map_map]
  congr 1
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_apply]
  cases a.args b with
  | inl u => cases u <;> rfl
  | inr i => rfl

#print axioms prints_draw
#print axioms prints.bury
end
end Bag.Effective.Flat
