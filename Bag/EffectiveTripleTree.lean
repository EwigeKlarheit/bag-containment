import Bag.EffectiveTripleTagTree
import Bag.EffectiveWidthPath

namespace Bag.Raw.Triple
open scoped Classical
noncomputable section
variable {V R : Type} {a : R → Type} {b : ℕ}

theorem has_chain (l r : Word b) (x y z : V) (s : Bool) :
    Has (chain l r x y z) [if s then z else x,y] := by
  cases s
  · refine Has.hide (((has_one _ _ _).left _).left _) ?_
    simp
  · refine Has.hide ((((has_one _ _ _).left _).right _).right _) ?_
    simp

theorem crown_chain (pos : 0 < b) (l r : Word b) (x y z : V) (ne : x ≠ z) (s : Bool) :
    Crown (chain l r x y z) [if s then z else x,y] [x,y,z] (8*b+4) := by
  cases s
  · refine Crown.adjust (Crown.hide
      (Crown.left (tagged pos _ _ _ _)
        (Crown.left (crown_one _ _ _) (tagged pos _ _ _ _) (has_one _ _ _) ?_)
        ((has_one _ _ _).left _) ?_) (L:=[x,y]) (S:=[x,y,z]) ?_ ?_) ?_ ?_ ?_
    all_goals simp
    all_goals first | omega | grind
  · refine Crown.adjust (Crown.hide
      (Crown.right (tagged pos _ _ _ _)
        (Crown.right (crown_one _ _ _) (tagged pos _ _ _ _) ((has_one _ _ _).left _) ?_)
        ((has_one _ _ _).left _) ?_) (L:=[z,y]) (S:=[x,y,z]) ?_ ?_) ?_ ?_ ?_
    all_goals simp
    all_goals first | omega | grind

theorem roots (m : Layout a) (t : R) (s : Bool) :
    Has (branch m t) [if s then m.z t else m.x t,m.y t] := by
  simp only [branch]
  apply Has.right
  split
  next e => simp only [← e,ite_self]; exact has_pair _ _ _
  next => exact (has_chain _ _ _ _ _ s).right _

theorem crown_branch (m : Layout a) (t : R) (s : Bool) :
    Crown (branch m t) [if s then m.z t else m.x t,m.y t] [m.x t,m.y t,m.z t]
      (20*m.b+10) := by
  simp only [branch]
  apply Crown.assoc
  split
  next e =>
    refine Crown.adjust (Crown.right (crown_value m.pos _ _)
      (Crown.right (crown_value m.pos _ _) (crown_pair m.pos _ _ _) (has_pair _ _ _) ?_)
      ((has_pair _ _ _).right _) ?_) ?_ ?_ ?_
    all_goals simp [← e]
    all_goals omega
  next e =>
    refine Crown.adjust (Crown.right (crown_value m.pos _ _)
      (Crown.right (crown_value m.pos _ _)
        (Crown.right (crown_value m.pos _ _) (crown_chain m.pos _ _ _ _ _ e s)
          (has_chain _ _ _ _ _ true) ?_)
        ((has_chain _ _ _ _ _ true).right _) ?_)
      (((has_chain _ _ _ _ _ false).right _).right _) ?_) ?_ ?_ ?_
    all_goals simp
    all_goals first | omega | grind

theorem piece (m : Layout a) (t : R) :
    Width.Piece (branch m t) (m.x t) (m.y t) (m.z t) (20*m.b+10) := by
  intro s
  obtain ⟨I,fin,f,u,mem,inj,root⟩ := (crown_branch m t s).2 (fresh_branch m t).2.1
  refine ⟨I,fin,f,u,mem,inj,root _ ⟨_,by simp,rfl⟩,root _ ⟨_,by simp,rfl⟩,?_⟩
  intro d
  obtain ⟨v,hv,g⟩ := roots m t d
  obtain ⟨j,rfl⟩ := (mem v).mp hv
  exact ⟨j,g _ (by simp),g _ (by simp)⟩

theorem acyclic (m : Layout a) (q : CQ a) (k : ℕ) (hq : q.Regular)
    (hj : Width.Join q.body m.x m.y m.z k) :
    Width.Acyclic (Gadget.expand (branch m) q).body (k*(20*m.b+10+1)+(20*m.b+10)) :=
  Width.join_expand _ _ _ _ _ _ _ hj (piece m) (nodup m q hq)

def size (q : Open ternary V) := Fintype.card q.Y

theorem card_tag (w : Word b) (x : V) : size (tag w x) ≤ 8*b := by
  have h : Fintype.card (Mark w) ≤ Fintype.card (Fin (4*b)) :=
    Fintype.card_le_of_injective (fun i : Mark w => i.val) Subtype.val_injective
  change Fintype.card (Aux w) ≤ _
  simp only [Aux,Fintype.card_sum,Fintype.card_fin] at *
  omega

theorem card_one (x y z : V) : size (one x y z) = 0 := by simp [size,one]
theorem card_hide {J : Type} [Fintype J] (q : Open ternary (V ⊕ J)) :
    size (hide q) = Fintype.card J + size q :=
  Fintype.card_sum
theorem card_join (q p : Open ternary V) :
    size (q.join p) = size q + size p :=
  Fintype.card_sum
theorem card_branch (m : Layout a) (t : R) :
    Fintype.card (branch m t).Y ≤ 40*m.b + 8 := by
  change size (branch m t) ≤ _
  have v (x : a t) : size (value (m.code none) x) ≤ 8*m.b+2 := by
    have h := card_tag (m.code none) (.inr () : a t ⊕ Unit)
    simp only [value,card_hide,card_join,card_one,Fintype.card_unit]
    omega
  have := v (m.x t)
  have := v (m.y t)
  have := v (m.z t)
  simp only [branch,card_join]
  split
  · have := card_tag (m.code (some (t,false))) (.inr () : a t ⊕ Unit)
    simp only [pair,card_hide,card_join,card_one,Fintype.card_unit]
    omega
  · have := card_tag (m.code (some (t,false))) (.inr false : a t ⊕ Bool)
    have := card_tag (m.code (some (t,true))) (.inr true : a t ⊕ Bool)
    simp only [chain,card_hide,card_join,card_one,Fintype.card_bool]
    omega

theorem path (m : Layout a) (q : CQ a) (k : ℕ) (hp : Width.Path q.body k) :
    Width.Path (Gadget.expand (branch m) q).body (k+(40*m.b+8)) :=
  Width.path_expand _ _ _ _ hp (card_branch m)

def rows (q : Open ternary V) := q.body.length

theorem length_branch (m : Layout a) (t : R) :
    (branch m t).body.length ≤ 20*m.b + 6 := by
  change rows (branch m t) ≤ _
  simp only [branch]
  split <;> simp [rows,value,pair,chain,Open.join,hide,tag,one] <;> omega

theorem length (m : Layout a) (q : CQ a) :
    (Gadget.expand (branch m) q).body.length ≤ q.body.length * (20*m.b + 6) := by
  let f := fun t : Atom a q.V => Gadget.wire (branch m t.sym) t.args
  change (Open.each f q.body).body.length ≤ _
  induction q.body with
  | nil => simp [Open.each,Open.unit]
  | cons t l ih =>
    have h := length_branch m t.sym
    have e : (f t).body.length = (branch m t.sym).body.length := List.length_map _
    simp only [Open.each,Open.join,List.length_append,List.length_map,List.length_cons,Nat.add_mul,one_mul]
    omega

#print axioms card_branch
#print axioms path
#print axioms length
#print axioms crown_chain
#print axioms piece
#print axioms acyclic
end
end Bag.Raw.Triple
