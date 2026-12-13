import Bag.EffectiveDrawPrim

namespace Bag.Effective.Flat
open Raw Corridor Gadget Encodable
open scoped Classical
noncomputable section
variable {A P V W R : Type} {a : R → Type}

theorem rename_comp {U : Type} (f : U → V) (g : V → W) :
    (Raw.Atom.rename (ar:=binary) g) ∘ Raw.Atom.rename f = Raw.Atom.rename (g ∘ f) := rfl

theorem wire_join (q p : Open binary P) (f : P → V) :
    wire (q.join p) f = (wire q f).join (wire p f) := by
  unfold Gadget.wire Open.join
  simp only [List.map_append,List.map_map,rename_comp,Sum.map_comp_map,Function.comp_id,Function.id_comp]

theorem wire_all (u : A → Open binary P) (l : List A) (f : P → V) :
    wire (Open.each u l) f = Open.each (fun i => wire (u i) f) l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [Open.each,Open.each,wire_join,ih]

theorem wire_center (q : Open binary (P ⊕ Unit)) (f : P → V) :
    wire (Corridor.center q) f = Corridor.center (wire q (Sum.map f id)) := by
  have eq : Sum.map f (@id (Unit ⊕ q.Y)) ∘ (Equiv.sumAssoc P Unit q.Y) =
      (Equiv.sumAssoc V Unit q.Y) ∘ Sum.map (Sum.map f id) id := by
    funext z
    rcases z with (u|t)|y <;> rfl
  unfold Gadget.wire Corridor.center
  simp only [List.map_map,rename_comp,eq]

theorem wire_ray {n : ℕ} (p : Path n) (u : P) (f : P → V) :
    wire (wire (arm p) (ends (Sum.inl u) (.inr ()))) (Sum.map f id) =
      wire (arm p) (ends (Sum.inl (f u)) (.inr ())) := by
  have eq : Sum.map (Sum.map f (@id Unit)) (@id (Fin (n+1))) ∘
      Sum.map (ends (Sum.inl u) (.inr ())) id =
      Sum.map (ends (Sum.inl (f u)) (.inr ())) id := by
    funext z
    rcases z with (_|_)|y <;> rfl
  unfold Gadget.wire
  simp only [List.map_map,rename_comp]
  exact congrArg (fun g => ({ Y := Fin (n+1), body := (arm p).body.map (fun t => t.rename g) } : Open binary (V ⊕ Unit))) eq

def fan (h b : ℕ) (t : Atom ℕ) :=
  (List.range t.2.length).map fun i => draw h b (encode (t.1,i)) (t.2[i]?.getD 0)

def drawOne (h b : ℕ) (t : Atom ℕ) := bury ((fan h b t).foldr join blank)
def drawAll (h b : ℕ) (q : Closed) := close q.1 ((q.2.map (drawOne h b)).foldr join blank)

variable (s : Schema a) (e : Envelope) (he : Covers s e) (pos : ∀ r, Nonempty (a r))
  (h : ℕ) (x : Names V)

theorem fan_eq (t : Raw.Atom a V) :
    fan h (capacity e) (stamp s x.tag t) =
      (s.pos t.sym).seq.map (fun i =>
        draw h (capacity e) (serial s ⟨t.sym,i⟩) (x.tag (t.args i))) := by
  simp only [fan,stamp,List.length_map]
  apply List.ext_getElem
  · simp
  intro i hi _
  have lt : i < (s.pos t.sym).seq.length := by simpa using hi
  have lt' : i < ((s.pos t.sym).seq.map (x.tag ∘ t.args)).length := by simpa
  simp only [List.getElem_map,List.getElem_range,List.getElem?_eq_getElem lt',
    Option.getD_some,serial,(s.pos t.sym).nd.idxOf_getElem i lt,Function.comp_apply]

theorem drawOne_spec (t : Raw.Atom a V) :
    prints bin x (wire (branch (layout s e he pos h) t.sym) t.args)
      (drawOne h (capacity e) (stamp s x.tag t)) := by
  rw [drawOne,fan_eq,branch,wire_center,wire_all]
  apply prints.bury
  apply prints.each
  intro i
  rw [rays,wire_ray]
  exact prints_draw _ _ _ _ _

theorem drawAll_spec (q : CQ a) (y : Names q.V) :
    ∃ v : Names (expand (branch (layout s e he pos h)) q).V,
      drawAll h (capacity e) (render s q y) =
        code bin (expand (branch (layout s e he pos h)) q) v := by
  simp only [drawAll,render,List.map_map,expand]
  apply prints.close
  exact prints.each _ _ _ (drawOne_spec s e he pos h y)

#print axioms drawOne_spec
#print axioms drawAll_spec
end
end Bag.Effective.Flat
