import Bag.EffectiveTint

/- Cut characterization of weak connectivity. The proof propagates an
   arbitrary edge-constant bit through all rays and then the shared hub. -/
namespace Bag.Raw.Corridor
open Bag.Effective.Flat
noncomputable section
variable {V W J R : Type} {a : R → Type} {n : ℕ}

def Agree (b : Edges V) (x : V → Bool) :=
  ∀ u ∈ b, x (u.args false) = x (u.args true)

def Connected (b : Edges V) :=
  Nonempty V ∧ ∀ x, Agree b x → ∀ v w, x v = x w

def Lock (q : Open binary V) (C : (V → Bool) → Prop) :=
  ∀ (x : V → Bool) (y : q.Y → Bool),
    Agree q.body (Sum.elim x y) →
    C x ∧ ∀ c, (∀ v, x v = c) → ∀ i, y i = c

theorem lock_each (f : J → Open binary V) (l : List J) (C : J → (V → Bool) → Prop)
    (h : ∀ i, Lock (f i) (C i)) :
    Lock (Open.each f l) (fun x => ∀ i ∈ l, C i x) := by
  induction l with
  | nil =>
    intro x y _
    exact ⟨by simp,fun _ _ i => Empty.elim i⟩
  | cons i l ih =>
    intro x y e
    have ey := h i x (y ∘ Sum.inl) (by
      intro u hu
      specialize e _ (List.mem_append_left _ (List.mem_map_of_mem (f:=Atom.rename _) hu))
      rw [show Sum.elim x (y ∘ Sum.inl) = Sum.elim x y ∘ Sum.map id Sum.inl by
        funext a; cases a <;> rfl]
      exact e)
    have ez := ih x (y ∘ Sum.inr) (by
      intro u hu
      specialize e _ (List.mem_append_right _ (List.mem_map_of_mem (f:=Atom.rename _) hu))
      rw [show Sum.elim x (y ∘ Sum.inr) = Sum.elim x y ∘ Sum.map id Sum.inr by
        funext a; cases a <;> rfl]
      exact e)
    constructor
    · exact List.forall_mem_cons.mpr ⟨ey.1,ez.1⟩
    · intro c ec
      rintro (j|j)
      · exact ey.2 c ec j
      · exact ez.2 c ec j

theorem ray_equal (x : Bool ⊕ Fin (n+1) → Bool)
    (P : Path n) (h : Agree (arm P).body x) :
    ∀ v, x v = x (.inl false) := by
  have t (i : ℕ) (e : i ≤ n+2) : x (varAt n i) = x (.inl false) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have s := h (arc P i) (List.mem_map_of_mem (List.mem_range.mpr e))
      by_cases p : P.lvl i < P.lvl (i+1)
      · simp [arc,p] at s
        exact s.symm.trans (ih (by omega))
      · simp [arc,p] at s
        exact s.trans (ih (by omega))
  rintro ((_ | _)|i)
  · rfl
  · simpa using t (n+2) le_rfl
  · simpa using t (i.val+1) (by omega)

theorem lock_ray (v : V) (P : Path n) :
    Lock (Gadget.wire (arm P) (ends (Sum.inl v) (.inr ())))
      (fun x => x (.inl v) = x (.inr ())) := by
  intro x y e
  let f := Sum.map (ends (Sum.inl v) (.inr ())) (@id (Fin (n+1)))
  have b := ray_equal ((Sum.elim x y) ∘ f) P (fun u hu =>
    e (u.rename f) (List.mem_map_of_mem hu))
  exact ⟨(b (.inl true)).symm,fun c ec i => (b (.inr i)).trans (ec (.inl v))⟩

theorem lock_piece (m : Layout a) (t : Raw.Atom a V) :
    Lock (Gadget.wire (branch m t.sym) t.args)
      (fun x => ∀ i j, x (t.args i) = x (t.args j)) := by
  rw [branch,wire_center,wire_all]
  let f := fun i => Gadget.wire (rays m t.sym i) (Sum.map t.args (@id Unit))
  let C := fun i (x : V ⊕ Unit → Bool) => x (.inl (t.args i)) = x (.inr ())
  have lock : ∀ i, Lock (f i) (C i) := by
    intro i
    unfold f
    rw [rays,wire_ray]
    exact lock_ray _ _
  intro x y e
  let z := Sum.elim x (y ∘ Sum.inl)
  have all := lock_each f (m.ports t.sym) C lock z (y ∘ Sum.inr) (by
    intro u hu
    have l := e (u.rename (Equiv.sumAssoc _ _ _)) (List.mem_map_of_mem hu)
    have eq : Sum.elim z (y ∘ Sum.inr) = Sum.elim x y ∘ (Equiv.sumAssoc _ _ _) := by
      funext a; rcases a with (_|_)|_ <;> rfl
    rw [eq]
    exact l)
  constructor
  · exact fun i j => (all.1 i (m.all _ i)).trans (all.1 j (m.all _ j)).symm
  · intro c ec
    obtain ⟨i⟩ := m.positive t.sym
    have e0 : y (.inl ()) = c := (all.1 i (m.all _ i)).symm.trans (ec _)
    have ez : ∀ u, z u = c := by
      rintro (v|⟨⟩)
      · exact ec v
      · exact e0
    rintro (⟨⟩|j)
    · exact e0
    · exact all.2 c ez j

theorem connected (m : Layout (Hub.ar a)) (q : CQ a) (hs : q.Safe) :
    Connected (Gadget.expand (branch m) (Hub.star q)).body := by
  let p := Hub.star q
  let f := fun t : Raw.Atom (Hub.ar a) p.V => Gadget.wire (branch m t.sym) t.args
  let C := fun (t : Raw.Atom (Hub.ar a) p.V) (x : p.V → Bool) =>
    ∀ i j, x (t.args i) = x (t.args j)
  refine ⟨⟨Sum.inl (.inl ())⟩,?_⟩
  intro x e
  have h := lock_each f p.body C (lock_piece m) (x ∘ Sum.inl) (x ∘ Sum.inr) (by
    have eq : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext v; cases v <;> rfl
    rw [eq]
    exact e)
  have eq (v : p.V) : x (.inl v) = x (.inl (.inl ())) := by
    rcases v with (⟨⟩|i)
    · rfl
    · obtain ⟨u,hu,j,rfl⟩ := hs i
      exact h.1 (Hub.tag u) (List.mem_map_of_mem hu) (.inr j) (.inl ())
  have k (v : (Gadget.expand (branch m) p).V) : x v = x (.inl (.inl ())) := by
    rcases v with (i|j)
    · exact eq i
    · exact h.2 _ eq j
  exact fun v w => (k v).trans (k w).symm

#print axioms lock_each
#print axioms lock_piece
#print axioms connected
end
end Bag.Raw.Corridor
