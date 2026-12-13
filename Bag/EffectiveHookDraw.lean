import Bag.EffectiveHookSchema
namespace Bag.Effective.Flat
open Raw Corridor Gadget
noncomputable section
variable {R V : Type} {a : R → Type} (s : Schema a)

def clean (z : Closed) : Closed := (z.1,z.2.filter fun t => !(t.1 == 1))
def taps (z : Closed) : List ℕ :=
  inLeft 0 :: (z.2.filter (fun t => t.1 == 1)).map (fun t => inRight (t.2.headD 0))
def arrows (l : List ℕ) : Piece := ([0],l.map fun i => (0,[.inl i,.inr 0]))

theorem clean_eq (q : CQ (Sel.ar a)) (x : Names q.V) :
    clean (render (selSchema s) q x) = render (selSchema s) (Sel.strip q) x := by
  refine Prod.ext rfl ?_
  simp only [clean,render,Sel.strip,List.filter_map]
  congr 1
  apply List.filter_congr
  rintro ⟨(_ | _)|i,f⟩ _ <;> rfl

theorem peel (x : Names V) (l : Raw.Body (Sel.ar a) V) :
    ((l.map (stamp (selSchema s) x.tag)).filter (fun t => t.1 == 1)).map
        (fun t => inRight (t.2.headD 0)) =
    (l.filterMap Sel.marker).map (inRight ∘ x.tag) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [List.map_cons,List.filter_cons,List.filterMap_cons]
    rcases u with ⟨(_ | _)|i,f⟩
    · exact ih
    · exact congrArg (List.cons (inRight (x.tag (f ())))) ih
    · rw [if_neg (by simp [stamp,selSchema,selSym])]
      exact ih

theorem arrow_eq (q : CQ (Sel.ar a)) (x : Names q.V) :
    prints bin (plus unitMark x) (Sel.hooks (Sel.tags q))
      (arrows (taps (render (selSchema s) q x))) := by
  refine ⟨unitMark,?_⟩
  simp only [arrows,taps,render,peel,Sel.hooks,Sel.tags,Sel.points,List.map_cons,List.map_map]
  rfl

def wpanel (e : Envelope) (q : Code) :=
  let z := erase q
  let u := raiseCode (clean z)
  close u.1 (join ((u.2.map (drawOne 1 (capacity (augment (selTable e))))).foldr join blank)
    (arrows (taps z)))

variable (e : Envelope) (he : Covers s e)
def gear := layout (cap (selSchema s)) (augment (selTable e))
    (cap_covers _ _ (sel_cover s e he)) (fun _ => ⟨.inl ()⟩) 1

theorem wpanel_eq (q : CQ (Sel.ar a)) (x : Names q.V) :
    ∃ v : Names (Sel.wired (gear s e he) q).V,
      wpanel e (code (selSchema s) q x) = code bin (Sel.wired (gear s e he) q) v := by
  simp only [wpanel,erase_code,clean_eq,raise_eq]
  let u := plus unitMark x
  let z := render (cap (selSchema s)) (Hub.star (Sel.strip q)) u
  have w : prints bin u (Sel.net (gear s e he) q)
      ((z.2.map (drawOne 1 (capacity (augment (selTable e))))).foldr join blank) := by
    simp only [z,render,List.map_map]
    exact prints.each _ _ _ (drawOne_spec _ _ _ _ _ u)
  exact (w.join (arrow_eq s q x)).close

#print axioms wpanel_eq
end
end Bag.Effective.Flat
