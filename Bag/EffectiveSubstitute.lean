import Bag.Raw

/- Replacement of every atom occurrence by a private copy of an arbitrary
   pure gadget. The reverse implication needs exact realization only on
   one target per database; auxiliary target points can be ignored by
   safe queries. -/
namespace Bag.Raw.Gadget
open scoped Classical
noncomputable section
variable {R S D E V W : Type} {a : R → Type} {b : S → Type}

def wire (q : Open b V) (f : V → W) : Open b W where
  Y := q.Y
  body := q.body.map (Atom.rename (Sum.map f id))

theorem eval_wire [Fintype D] (q : Open b V) (f : V → W)
    (d : Input b D) (x : W → D) : (wire q f).eval d x = q.eval d (x ∘ f) := by
  unfold wire Open.eval
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Body.wt_rename, Sum.elim_comp_map]
  rfl

abbrev Family {R S : Type} (a : R → Type) (b : S → Type) :=
  (r : R) → Open b (a r)

variable (G : Family a b)

def expand (q : CQ a) : CQ b :=
  (Open.each (fun u : Atom a q.V => wire (G u.sym) u.args) q.body).close

def read [Fintype D] (d : Input b D) : Input a D := fun r => (G r).eval d

theorem eval_expand [Fintype D] (q : CQ a) (d : Input b D) :
    (expand G q).eval d = q.eval (read G d) := by
  rw [expand, Open.eval_close, CQ.eval]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [Open.eval_each, eval_wire, Body.wt, read]

structure Realizes (e : D → E) (d : Input a D) (t : Input a E) : Prop where
  inj : Function.Injective e
  on_image : ∀ r x, t r (e ∘ x) = d r x
  range : ∀ r x, t r x ≠ 0 → ∀ i, x i ∈ Set.range e

theorem exact_count [Fintype D] [Fintype E] (q : CQ a) (hq : q.Safe)
    {e : D → E} {d : Input a D} {t : Input a E} (h : Realizes e d t) :
    q.eval d = q.eval t := by
  refine Fintype.sum_of_injective (fun x : q.V → D => e ∘ x)
    (fun x y he => funext fun v => h.inj (congrFun he v)) _ _ ?_ ?_
  · intro y hy
    by_contra hn
    apply hy
    have ran (v : q.V) : y v ∈ Set.range e := by
      obtain ⟨u,hu,i,rfl⟩ := hq v
      apply h.range u.sym (y ∘ u.args) _ i
      intro hz
      exact hn (List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨u,hu,hz⟩))
    choose x hx using ran
    exact ⟨x,funext hx⟩
  · intro x
    unfold Body.wt
    congr 1
    exact List.map_congr_left fun u _ => (h.on_image u.sym (x ∘ u.args)).symm

def Faithful : Prop :=
  ∀ (D : Type) [Fintype D] (d : Input a D),
    ∃ (E : Type) (_ : Fintype E) (t : Input b E) (e : D → E),
      IsSet t ∧ Realizes e d (read G t)

theorem transfer (faith : Faithful G) (q p : CQ a) (hq : q.Safe) (hp : p.Safe) :
    ((expand G q).Bag (expand G p) ↔ q.Bag p) ∧
    ((expand G q).SetInput (expand G p) ↔ q.Bag p) := by
  have fwd (h : q.Bag p) : (expand G q).Bag (expand G p) := by
    intro E _ t
    rw [eval_expand,eval_expand]
    exact h E _
  have bwd (h : (expand G q).SetInput (expand G p)) : q.Bag p := by
    intro D _ d
    obtain ⟨E,inst,t,e,hs,hh⟩ := faith D d
    specialize h E t hs
    rw [eval_expand,eval_expand] at h
    rw [exact_count _ hq hh,exact_count _ hp hh]
    exact h
  exact ⟨⟨fun h => bwd (fun D _ d _ => h D d),fwd⟩,
    bwd,fun h D _ d _ => fwd h D d⟩

#print axioms eval_expand
#print axioms exact_count
#print axioms transfer
end
end Bag.Raw.Gadget
