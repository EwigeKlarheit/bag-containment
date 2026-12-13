import Bag.EffectiveGraphHeight
import Bag.EffectiveHookPoints

namespace Bag.Effective.Flat
open Raw
noncomputable section
variable {R V : Type} {a : R → Type} (s : Schema a)

def selSym : (Bool ⊕ R) → ℕ
  | .inl b => boolMark.tag b
  | .inr i => s.sym i + 2

def selSchema : Schema (Sel.ar a) where
  sym := selSym s
  inj := by
    rintro ((_ | _)|x) ((_ | _)|y) e <;> first | rfl | exact congrArg Sum.inr (s.inj (Nat.add_right_cancel e)) | cases e
  pos
    | .inl false => boolMark.toListing
    | .inl true => unitMark.toListing
    | .inr r => {
        seq := .inl false :: .inl true :: (s.pos r).seq.map Sum.inr
        nd := by
          rw [List.nodup_cons,List.nodup_cons]
          exact ⟨(by simp; intro e; cases e),by simp,(s.pos r).nd.map Sum.inr_injective⟩
        all := by
          rintro ((_ | _)|i)
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_map_of_mem ((s.pos r).all i))) }

def selTable (e : Envelope) : Envelope :=
  (0,2) :: (1,1) :: e.map (fun z => (z.1+2,z.2+2))

theorem sel_cover (e : Envelope) (h : Covers s e) : Covers (selSchema s) (selTable e) := by
  rintro ((_ | _)|r)
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,h r,?_⟩))
    simp [selSchema,selSym]

def threeNames : Names (Option Bool) where
  seq := [some false,some true,none]
  nd := by simp
  all := by rintro (_|(_|_)) <;> simp
  tag := Sel.three 0 1 2
  inj := by rintro (_|(_|_)) (_|(_|_)) h <;> first | rfl | cases h

def tab (i j : ℕ) (v : Atom ℕ) : Atom Term :=
  (v.1+2,.inl i :: .inl j :: v.2.map Sum.inr)

def sample (i j : ℕ) (u : Closed) : Piece := (u.1,u.2.map (tab i j))
def pinsAt (i : ℕ) : Piece := ([],[(1,[.inl i])])
def start : Piece := ([],[(0,[.inl 0,.inl 1]),(1,[.inl 1])])
def frontEnd (x y : Closed) := join (join start (sample 1 1 y)) (sample 0 0 x)
def sendLeft (x y : Closed) := close [0,1]
  (join (join (frontEnd x y) (pinsAt 0)) (sample 0 1 x))
def sendRight (x y : Closed) := close [0,1,2]
  (join (join (join (frontEnd x y) (pinsAt 2)) (sample 2 1 y))
    ((List.replicate 2 (sample 0 2 x)).foldr join blank))

theorem copy_eq (v : Names V) (i j : V) (q : CQ a) (x : Names q.V) :
    prints (selSchema s) v (Sel.copy i j q) (sample (v.tag i) (v.tag j) (render s q x)) := by
  refine ⟨x,?_⟩
  simp only [sample,render,List.map_map,Sel.copy]
  congr 1; apply List.map_congr_left
  intro u _
  simp only [Function.comp_apply,Sel.extend,selSchema,stamp,tab,List.map_cons,List.map_map]
  rfl

def selPair (p : Pair) : Pair :=
  (0,sendLeft (erase p.2.1) (erase p.2.2),sendRight (erase p.2.1) (erase p.2.2))

theorem selPair_eq (q p : CQ a) (x : Names q.V) (y : Names p.V) :
    ∃ (u : Names (Sel.Q q p).V) (v : Names (Sel.P' q p).V),
      selPair (0,code s q x,code s p y) =
        (0,code (selSchema s) (Sel.Q q p) u,code (selSchema s) (Sel.P' q p) v) := by
  have la : prints (selSchema s) boolMark (Sel.gate false true) start := ⟨zero,rfl⟩
  have lb : prints (selSchema s) boolMark (Sel.weight false) (pinsAt 0) := ⟨zero,rfl⟩
  let t := some false
  let b := some true
  have ra : prints (selSchema s) threeNames (Sel.gate t b) start := ⟨zero,rfl⟩
  have rb : prints (selSchema s) threeNames (Sel.weight none) (pinsAt 2) := ⟨zero,rfl⟩
  have l := (la.join (copy_eq s boolMark true true p y)).join (copy_eq s boolMark false false q x)
  have r := (ra.join (copy_eq s threeNames b b p y)).join (copy_eq s threeNames t t q x)
  obtain ⟨u,hu⟩ := ((l.join lb).join (copy_eq s boolMark false true q x)).close
  obtain ⟨v,hv⟩ := (((r.join rb).join (copy_eq s threeNames none b p y)).join
    (pow_spec (copy_eq s threeNames t none q x) 2)).close
  refine ⟨u,v,?_⟩
  simp only [selPair,erase_code]
  exact Prod.ext rfl (Prod.ext hu hv)

#print axioms sel_cover
#print axioms selPair_eq
end
end Bag.Effective.Flat
