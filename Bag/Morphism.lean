import Bag.Dichotomy

namespace Bag
noncomputable section

variable {α β σ : Type*}

/-- Pointwise substitution of values in the finite output table. -/
def Labels.map (f : α → β) (v : Labels α) : Labels β where
  x i := f (v.x i)
  unit i j := f (v.unit i j)
  T i j := f (v.T i j)
  T₂ i j := f (v.T₂ i j)
  T₃ i j := f (v.T₃ i j)
  G a z i j := f (v.G a z i j)
  Z i := f (v.Z i)
  D₂ j i := f (v.D₂ j i)
  D₃ j i := f (v.D₃ j i)

def Values.map (f : α → β) (v : Values σ α) : Values σ β where
  toLabels := v.toLabels.map f
  X s i := f (v.X s i)
  Y s j i := f (v.Y s j i)
  R s j z i := f (v.R s j z i)

variable [SemilatticeSup α] [OrderBot α] [Info α]
variable [SemilatticeSup β] [OrderBot β] [Info β]

/-- Preservation of all finite joint entropies up to a global scale. -/
def Profile (f : α → β) (r : ℝ) : Prop :=
  ∀ t : Finset α, H (t.sup f) = r * H (t.sup id)

namespace Profile
open Finset
variable {f : α → β} {r : ℝ}

theorem of_sup (sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b)
    (height : ∀ a, H (f a) = r * H a) : Profile f r := by
  classical
  have join (t : Finset α) (ht : t.Nonempty) : f (t.sup id) = t.sup f := by
    induction t using Finset.induction with
    | empty => exact (Finset.not_nonempty_empty ht).elim
    | insert a t _ ih =>
      rcases t.eq_empty_or_nonempty with emp|ne
      · simp [emp]
      rw [sup_insert,sup_insert,sup,ih ne]; rfl
  intro t
  rcases t.eq_empty_or_nonempty with emp|ne
  · simp only [emp,sup_empty,Info.zero,mul_zero]
  rw [← join t ne,height]

variable (h : Profile f r)
include h

theorem finite {ι : Type*} (t : Finset ι) (x : ι → α) :
    H (t.sup (fun i => f (x i))) = r * H (t.sup x) := by
  classical
  simpa only [Finset.sup_image,Function.comp_def,id_eq] using h (t.image x)

theorem single (a : α) : H (f a) = r * H a := by
  simpa only [sup_singleton,id_eq] using h {a}

theorem two (a b : α) : H (f a ⊔ f b) = r * H (a ⊔ b) := by
  classical
  simpa only [sup_insert,sup_singleton,id_eq] using h {a,b}

theorem three (a b c : α) : H (f a ⊔ (f b ⊔ f c)) = r * H (a ⊔ (b ⊔ c)) := by
  classical
  simpa only [sup_insert,sup_singleton,id_eq] using h {a,b,c}

theorem four (a b c d : α) :
    H (f a ⊔ (f b ⊔ (f c ⊔ f d))) = r * H (a ⊔ (b ⊔ (c ⊔ d))) := by
  classical
  simpa only [sup_insert,sup_singleton,id_eq] using h {a,b,c,d}

theorem cond (a b : α) : C (f a) (f b) = r * C a b := by
  rw [C,C,h.two,h.single,mul_sub]

theorem cond₂ (a b c : α) : C (f a) (f b ⊔ f c) = r * C a (b ⊔ c) := by
  rw [C,C,h.three,h.two,mul_sub]

theorem cond₃ (a b c d : α) :
    C (f a) (f b ⊔ (f c ⊔ f d)) = r * C a (b ⊔ (c ⊔ d)) := by
  rw [C,C,h.four,h.three,mul_sub]

theorem mi (a b : α) : I (f a) (f b) = r * I a b := by
  rw [I,I,h.two,h.single,h.single,mul_sub,mul_add]

theorem cm (a b c : α) : J (f a) (f b) (f c) = r * J a b c := by
  simp only [J,sup_assoc,h.single,h.two,h.three,mul_sub,mul_add]

end Profile

namespace Charge
/-- `Scales r a b` compares only the value of each charge, since the output
    sentence does not inspect the proof-oriented `Spec` field. -/
def Scales (r : ℝ) (a b : Charge) : Prop := a.val = r * b.val

namespace Scales
variable {r : ℝ}

theorem plus {a b c d : Charge} (u : Scales r a b) (v : Scales r c d) :
    Scales r (a ⊞ c) (b ⊞ d) := by
  change a.val + c.val = r * (b.val + d.val)
  exact (congrArg₂ (· + ·) u v).trans (mul_add _ _ _).symm

theorem all [Fintype σ] {a b : σ → Charge} (e : ∀ i, Scales r (a i) (b i)) :
    Scales r (Charge.all a) (Charge.all b) := by
  change ∑ i, (a i).val = r * ∑ i, (b i).val
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => e i)

theorem guard {p : Prop} [Decidable p] {a b : Charge} (e : Scales r a b) :
    Scales r (when' p a) (when' p b) := by
  change (if p then a.val else 0) = r * (if p then b.val else 0)
  split <;> [exact e; exact (mul_zero _).symm]

theorem pairs {a b : Ix → Ix → Charge} (e : ∀ i j, Scales r (a i j) (b i j)) :
    Scales r (Charge.pairs a) (Charge.pairs b) := by
  unfold Charge.pairs
  apply all; intro i; apply all; intro j; apply guard; exact e i j

theorem triples {a b : Ix → Ix → Ix → Charge} (e : ∀ i j k, Scales r (a i j k) (b i j k)) :
    Scales r (Charge.triples a) (Charge.triples b) := by
  unfold Charge.triples
  apply all; intro i; apply all; intro j; apply all; intro k
  apply guard; apply guard; apply guard; exact e i j k

theorem quads {a b : Ix → Ix → Ix → Ix → Charge}
    (e : ∀ i j k l, Scales r (a i j k l) (b i j k l)) :
    Scales r (Charge.quads a) (Charge.quads b) := by
  unfold Charge.quads
  apply all; intro i; apply all; intro j; apply all; intro k; apply all; intro l
  apply guard; apply guard; apply guard; apply guard; apply guard; apply guard; exact e i j k l

end Scales
end Charge

namespace Profile
open Charge Finset
variable {f : α → β} {r : ℝ} (h : Profile f r) {p : ℕ}
include h

theorem total (x : Ix → α) : Scales r (tc (fun i => f (x i))) (tc x) := by
  change (∑ i, H (f (x i))) - H (univ.sup (fun i => f (x i))) =
      r * ((∑ i, H (x i)) - H (univ.sup x))
  rw [h.finite, mul_sub,Finset.mul_sum]
  exact congrArg (· - r * H (univ.sup x)) (sum_congr rfl (fun i _ => h.single (x i)))

theorem move (A : Arr α) (Y Z : Ix → α) :
    Scales r (moveCost (fun i j => f (A i j)) (fun i => f (Y i)) (fun i => f (Z i)))
      (moveCost A Y Z) := by
  apply Scales.pairs; intro i j; exact h.cond₂ _ _ _

variable (l : Labels α)

theorem quality (A : Arr α) :
    Scales r ((l.map f).quality (fun i j => f (A i j))) (l.quality A) := by
  apply Scales.plus
  · apply Scales.pairs; intro i j
    apply Scales.plus; exact h.cond₂ _ _ _
    apply Scales.plus; exact h.cond₂ _ _ _
    apply Scales.plus; exact h.cond₂ _ _ _
    apply Scales.plus; exact h.mi _ _
    exact h.mi _ _
  · apply Scales.triples; intro i j k
    apply Scales.plus <;> exact h.cond₂ _ _ _

theorem origin : Scales r (l.map f).origin l.origin := by
  apply Scales.plus; exact h.total l.x
  apply Scales.plus; exact h.quality l l.E
  apply Scales.plus; exact h.quality l l.T
  apply Scales.plus; exact h.quality l l.T₂
  apply Scales.plus; exact h.quality l l.T₃
  apply Scales.plus
  · apply Scales.triples; intro i j k; exact h.cond₂ _ _ _
  · apply Scales.quads; intro i j k m; exact h.cond₃ _ _ _ _

theorem localCost (V : Ix → α) :
    Scales r ((l.map f).localCost (fun i => f (V i))) (l.localCost V) := by
  apply Scales.all; intro i; exact h.cond _ _

theorem readCost (D : Fin p → Ix → α) (pos : 0 < p) :
    Scales r ((l.map f).readCost (fun j i => f (D j i)) pos) (l.readCost D pos) := by
  apply Scales.plus
  · apply Scales.all; intro j; exact h.localCost l (D j)
  · apply Scales.all; intro i; exact h.cond _ _

theorem cross (a : Action) (z : Bool) :
    Scales r ((l.map f).cross a z) (l.cross a z) := by
  apply Scales.plus; exact h.quality l (l.G a z)
  apply Scales.quads; intro i j k m
  cases a <;> exact h.cond₃ _ _ _ _

theorem stable : Scales r (l.map f).stable l.stable := by
  apply Scales.plus; exact h.localCost l l.Z
  apply Scales.plus; exact h.readCost l l.D₂ (by decide)
  apply Scales.plus; exact h.readCost l l.D₃ (by decide)
  apply Scales.all; intro a; apply Scales.all; intro z; exact h.cross l a z

theorem turn (D : Fin p → Ix → α) :
    Scales r ((l.map f).turn (fun j i => f (D j i))) (l.turn D) := by
  apply Scales.all; intro j; exact h.move l.T (D j) (D (succR j))

theorem border : Scales r (l.map f).border l.border := by
  apply Scales.plus; exact h.turn l l.D₂
  apply Scales.plus; exact h.turn l l.D₃
  apply Scales.all; intro a; apply Scales.all; intro z; exact h.move (l.G a z) l.Z l.Z

theorem chip : Scales r (l.map f).chip l.chip :=
  (h.origin l).plus ((h.stable l).plus (h.border l))

variable (v : Values σ α)

theorem lane (s : σ) (j z : Bool) (a : Action) (d : σ) :
    Scales r ((v.map f).lane s j z a d) (v.lane s j z a d) := by
  apply Scales.plus; exact h.localCost v.toLabels (v.R s j z)
  apply Scales.plus; exact h.move (v.G a z) (v.Y s j) (v.R s j z)
  apply Scales.all; intro i; exact h.cond _ _

theorem outcome (s : σ) (j : Bool) (a : Action) (d : σ) :
    Scales r ((v.map f).outcome s j a d) (v.outcome s j a d) := by
  apply Scales.plus; exact h.localCost v.toLabels (v.Y s j)
  apply Scales.plus; exact h.lane v s j false a d
  apply Scales.plus; exact h.lane v s j true a d
  apply Scales.all; intro i; exact h.mi _ _

theorem direct (s : σ) (a : Action) (d : σ) :
    Scales r ((v.map f).direct s a d) (v.direct s a d) := by
  apply Scales.plus; exact h.outcome v s false a d
  apply Scales.all; intro i; exact h.cond _ _

theorem branch (s : σ) (a : Action) (d k : σ) (D : Fin p → Ix → α) :
    Scales r ((v.map f).branch s a d k (fun j i => f (D j i))) (v.branch s a d k D) := by
  apply Scales.plus; exact h.outcome v s false .stay d
  apply Scales.plus; exact h.outcome v s true a k
  apply Scales.plus
  · apply Scales.all; intro i; exact h.cond₂ _ _ _
  · apply Scales.all; intro j; apply Scales.all; intro i
    split <;> exact h.cm _ _ _

theorem instruction (s : σ) (op : Ins σ) :
    Scales r ((v.map f).instruction s op) (v.instruction s op) := by
  cases op with
  | halt => exact (mul_zero r).symm
  | stay d => exact h.direct v s .stay d
  | add₂ d => exact h.direct v s .inc₂ d
  | add₃ d => exact h.direct v s .inc₃ d
  | test₂ d k => exact h.branch v s .dec₂ d k v.D₂
  | test₃ d k => exact h.branch v s .dec₃ d k v.D₃

theorem control [Fintype σ] (prog : σ → Ins σ) :
    Scales r ((v.map f).control prog) (v.control prog) := by
  apply Scales.all; intro s
  exact (h.localCost v.toLabels (v.X s)).plus (h.instruction v s (prog s))

theorem penalty [Fintype σ] (prog : σ → Ins σ) :
    ((v.map f).penalty prog).val = r * (v.penalty prog).val :=
  (h.chip v.toLabels).plus (h.control v prog)

theorem signal (s : σ) : (v.map f).signal s = r * v.signal s :=
  h.cm (v.X s 0) (v.Z 1) (v.T 0 1)

/-- A positive change of entropy units preserves the output inequality,
    for every real coefficient and every interpretation of the whole table. -/
theorem law_iff (hr : 0 < r) [Fintype σ] (prog : σ → Ins σ) (i : σ)
    (w : Values (St σ) α) (N : ℝ) : Law prog i (w.map f) N ↔ Law prog i w N := by
  unfold Law
  rw [h.signal,h.penalty,mul_left_comm N r,mul_le_mul_iff_right₀ hr]

end Profile

#print axioms Profile.of_sup
#print axioms Profile.law_iff
end
end Bag
