import Bag.EffectiveFlat

/- The finite flat search is extensionally the project's typed CQ
   semantics on the Boolean fragment, with change of finite domain. -/
namespace Bag.Effective.Flat
open FiniteSearch
open scoped Classical
noncomputable section

structure Listing (V : Type) where
  seq : List V
  nd : seq.Nodup
  all : ∀ v, v ∈ seq

structure Names (V : Type) extends Listing V where
  tag : V → ℕ
  inj : Function.Injective tag

structure Schema {R : Type} (a : R → Type) where
  sym : R → ℕ
  inj : Function.Injective sym
  pos : ∀ r, Listing (a r)

variable {V R D : Type} {a : R → Type} {n : ℕ}
variable (s : Schema a)

def names (x : Names V) := x.seq.map x.tag

def stamp {W : Type} (f : V → W) (u : Raw.Atom a V) : Atom W :=
  (s.sym u.sym,(s.pos u.sym).seq.map (f ∘ u.args))

def code (q : Raw.CQ a) (x : Names q.V) : Code :=
  (names x,[],q.body.map (stamp s (Sum.inl ∘ x.tag)))

def atomKey (e : D ≃ Fin n) (r : R) (g : a r → D) : Atom ℕ :=
  (s.sym r,(s.pos r).seq.map (fun i => (e (g i)).val))

def key (e : D ≃ Fin n) (p : Σ r, a r → D) := atomKey s e p.1 p.2

theorem key_inj (e : D ≃ Fin n) : Function.Injective (key s e) := by
  rintro ⟨r,f⟩ ⟨t,g⟩ h
  have rt : r = t := s.inj (congrArg Prod.fst h)
  subst t
  have eq := congrArg Prod.snd h
  have fg : f = g := by
    funext i
    exact e.injective (Fin.ext (List.map_inj_left.mp eq i ((s.pos r).all i)))
  rw [fg]

def decoded (sets : Bool) (e : D ≃ Fin n) (d : DB) : Raw.Input a D :=
  fun r g => read sets d (atomKey s e r g)

theorem isSet_decoded (e : D ≃ Fin n) (d : DB) : Raw.IsSet (decoded s true e d) :=
  fun _ _ => min_le_right _ _

theorem row_key (q : Raw.CQ a) (x : Names q.V) (e : D ≃ Fin n)
    (y : q.V → D) (u : Raw.Atom a q.V) :
    row (represent x.tag x.seq (fun v => (e (y v)).val)) (stamp s (Sum.inl ∘ x.tag) u) =
      atomKey s e u.sym (y ∘ u.args) := by
  simp only [row,stamp,atomKey,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  exact lookup x.inj _ _ (x.all (u.args i))

variable [Fintype D]

theorem count_code (sets : Bool) (q : Raw.CQ a) (x : Names q.V) (e : D ≃ Fin n)
    (d : DB) :
    count sets 0 (code s q x) (n,[],d) = q.eval (decoded s sets e d) := by
  unfold count
  rw [Nat.zero_add]
  apply enum_sum x.inj x.nd x.all e
  intro y
  unfold point
  rw [if_pos (by rfl),body,Raw.Body.wt]
  simp only [code,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro a _
  exact congrArg (read sets d) (row_key s q x e y a).symm

theorem empty_count (sets : Bool) (q : Raw.CQ a) (x : Names q.V)
    (w : Trial) (h : w.2.1 ≠ []) : count sets 0 (code s q x) w = 0 := by
  unfold count
  have z (u : Env) : point sets (code s q x) w u = 0 :=
    if_neg (fun e => h e.symm)
  rw [show point sets (code s q x) w = fun _ => 0 from funext z]
  simp

variable [Fintype R] [∀ r, Fintype (a r)]

theorem encode_db (sets : Bool) (e : D ≃ Fin n)
    (d : Raw.Input a D) (hs : sets = true → Raw.IsSet d) :
    ∃ w : DB, decoded s sets e w = d := by
  let g (p : Σ r, a r → D) : ℕ := d p.1 p.2
  let l := (Finset.univ : Finset (Σ r, a r → D)).toList
  refine ⟨represent (key s e) l g,?_⟩
  funext r u
  have eq : look (represent (key s e) l g) (atomKey s e r u) = d r u :=
    lookup (key_inj s e) g l (v:=⟨r,u⟩) (by simp [l])
  rw [decoded,read,eq]
  split
  · exact min_eq_left (hs (by assumption) r u)
  · rfl

theorem included_iff (sets : Bool) (q p : Raw.CQ a) (x : Names q.V) (y : Names p.V) :
    Included sets (0,code s q x,code s p y) ↔
      ∀ (D : Type) [Fintype D] (d : Raw.Input a D), (sets = true → Raw.IsSet d) →
        q.eval d ≤ p.eval d := by
  constructor
  · intro h D _ d hs
    let e := Fintype.equivFin D
    obtain ⟨w,rfl⟩ := encode_db s sets e d hs
    rw [← count_code s sets q x e,← count_code s sets p y e]
    exact h _
  · intro h w
    rcases w with ⟨k,r,d⟩
    cases r with
    | nil =>
      rw [count_code s sets q x (Equiv.refl _),count_code s sets p y (Equiv.refl _)]
      apply h
      rintro rfl
      exact isSet_decoded _ _ _
    | cons i r =>
      rw [empty_count s sets q x _ (by simp),empty_count s sets p y _ (by simp)]

theorem included_bag (q p : Raw.CQ a) (x : Names q.V) (y : Names p.V) :
    Included false (0,code s q x,code s p y) ↔ q.Bag p := by
  simp only [included_iff,Raw.CQ.Bag,Bool.false_eq_true,false_implies,forall_const]

theorem included_set (q p : Raw.CQ a) (x : Names q.V) (y : Names p.V) :
    Included true (0,code s q x,code s p y) ↔ q.SetInput p := by
  simp only [included_iff,Raw.CQ.SetInput,true_implies]

#print axioms count_code
#print axioms included_bag
#print axioms included_set
end
end Bag.Effective.Flat
