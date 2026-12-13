import Bag.EffectiveGridSyntax
import Bag.EffectiveTripleBase

/- The arity and the ternary coding length are constants.  Distinctness
   of role names is needed only within the scope of a single atom. -/
namespace Bag.Effective.Mesh.Grid
open Raw
open scoped Classical
noncomputable section
variable {V J I W : Type}

def first : ∀ s : Sym, ar s
  | .M | .K | .L | .mark => (0 : Fin 3)
  | .T | .B | .G | .P0 | .P1 | .N0 | .N1 | .factor => false

def middle : ∀ s : Sym, ar s
  | .M | .K | .L | .mark => (1 : Fin 3)
  | .T | .B | .G | .P0 | .P1 | .N0 | .N1 | .factor => true

def last : ∀ s : Sym, ar s
  | .M | .K | .L | .mark => (2 : Fin 3)
  | .T | .B | .G | .P0 | .P1 | .N0 | .N1 | .factor => false

theorem cover : ∀ s i, i = first s ∨ i = middle s ∨ i = last s := by
  intro s
  cases s <;> simp only [first,middle,last,ar] <;> intro i <;> fin_cases i <;> decide

theorem sym_card : Fintype.card Sym = 12 := by decide

def layout : Triple.Layout ar where
  x := first
  y := middle
  z := last
  xy := by intro s; cases s <;> simp only [first,middle,ar] <;> decide
  yz := by intro s; cases s <;> simp only [last,middle,ar] <;> decide
  cover := cover
  b := 5
  pos := by decide
  code := Classical.choice (Triple.codes 5 (by rw [sym_card]; decide))

structure Proper (b : Plan I W) : Prop where
  disj : ∀ i l, b.atom i ≠ b.node l
  step : ∀ l ∈ b.neg, ∀ i s, i::s <:+ l → b.node s ≠ b.node (i::s)

theorem inj_pair {u v : V} (h : u ≠ v) : Function.Injective (pair u v) := by
  rintro (_|_) (_|_) e
  · rfl
  · exact (h e).elim
  · exact (h e.symm).elim
  · rfl

theorem inj_tri {u v w : V} (a : u ≠ v) (b : v ≠ w) (c : u ≠ w) :
    Function.Injective (tri u v w) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
  | rfl
  | exact (a h).elim
  | exact (a h.symm).elim
  | exact (b h).elim
  | exact (b h.symm).elim
  | exact (c h).elim
  | exact (c h.symm).elim

theorem reg_bind [Fintype J] {o : Open ar (V ⊕ J)} (h : o.Regular) :
    (bind o).Regular := Body.Regular.rename h (Equiv.sumAssoc V J o.Y).injective

theorem reg_lead {o : Open ar V} {a : Atom ar V}
    (ha : Function.Injective a.args) (h : o.Regular) : (lead a o).Regular := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hu
  · exact Sum.inl_injective.comp ha
  · exact h _ hu

theorem reg_single {a : Atom ar V} (ha : Function.Injective a.args) :
    (single a).Regular := reg_lead ha Open.regular_unit

variable (b : Plan I W) (idx : List I → ℕ)

theorem reg_tree (hb : Proper b) (f : W → V) (t r : V)
    (hf : Function.Injective f) (ht : ∀ w, t ≠ f w) (hr : ∀ w, r ≠ f w)
    (l : List I) (hl : ∃ k ∈ b.neg, l <:+ k) :
    Body.Regular (rTree b f t r l) := by
  induction l with
  | nil =>
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact inj_pair (ht _)
  | cons i s ih =>
    obtain ⟨k,hk,hs⟩ := hl
    intro a ha
    rw [rTree] at ha
    simp only [List.cons_append, List.nil_append, List.mem_cons] at ha
    rcases ha with rfl|rfl|ha
    · exact inj_tri (hr _) (hf.ne (hb.disj i s).symm) (hr _)
    · exact inj_tri (hf.ne (hb.disj i s).symm) (hf.ne (hb.disj i (i::s)))
        (hf.ne (hb.step k hk i s hs))
    · exact ih ⟨k,hk,(List.suffix_cons _ _).trans hs⟩ _ ha

theorem reg_body (hb : Proper b) (f : W → V) (t r : V)
    (hf : Function.Injective f) (ht : ∀ w, t ≠ f w) (hr : ∀ w, r ≠ f w)
    (ne : t ≠ r) : Body.Regular (rBody b idx f t r) := by
  intro a ha
  simp only [rBody, List.mem_append, List.mem_singleton, List.mem_map,
    List.mem_flatMap] at ha
  rcases ha with ((rfl|⟨w,_,rfl⟩)|⟨l,_,ha⟩)|⟨l,hl,ha⟩
  · exact inj_pair ne
  · exact inj_tri ne.symm (ht w) (hr w)
  · simp only [rLeaf, List.mem_append, List.mem_replicate, List.mem_singleton,
      List.mem_map] at ha
    rcases ha with (⟨_,rfl⟩|rfl)|⟨i,_,rfl⟩
    · exact inj_pair (ht _)
    · exact inj_pair (ht _)
    · exact inj_pair (hf.ne (hb.disj i l).symm)
  · simp only [rTwig, List.mem_append, List.mem_replicate, List.mem_singleton] at ha
    rcases ha with (⟨_,rfl⟩|rfl)|ha
    · exact inj_pair (hr _)
    · exact inj_pair (hr _)
    · exact reg_tree b hb f t r hf ht hr l ⟨l,hl,List.suffix_refl _⟩ _ ha

theorem reg_row [Fintype W] (hb : Proper b) (t : V) : (rRow b idx t).Regular :=
  reg_body b idx hb _ _ _ (Sum.inr_injective.comp Sum.inr_injective)
    (by intro; nofun) (by intro; nofun) (by nofun)

local macro "regular_scope" : tactic => `(tactic|
  repeat' (first
  | apply Open.Regular.join
  | apply Open.Regular.power
  | (apply Open.regular_each; intro i)
  | apply reg_bind
  | apply reg_lead
  | apply reg_single
  | apply inj_pair
  | apply inj_tri
  | (simp_all <;> done)
  | exact Open.regular_unit
  | exact Sum.inl_injective.ne (Ne.symm (by assumption))
  ))

theorem reg_pick (t r : V) (ne : t ≠ r) : (rPick t r).Regular := by
  unfold rPick
  regular_scope

theorem reg_diag (t : V) : (rDiag b t).Regular := by
  unfold rDiag
  apply reg_bind
  apply reg_lead
  · exact inj_pair (by nofun)
  · exact (reg_pick _ _ (by nofun)).power _

theorem reg_plus (t r : V) (ne : t ≠ r) (l : List I) : (rPlus b idx t r l).Regular := by
  unfold rPlus rP rPull
  regular_scope

theorem reg_minus (t r : V) (l : List I) : (rMinus b idx t r l).Regular := by
  unfold rMinus rChain rN rPush
  regular_scope

theorem reg_right (t : V) : (rRight b idx t).Regular := by
  apply reg_bind
  apply reg_lead
  · exact inj_pair (by nofun)
  · exact ((((reg_single (a:=T _ _) (inj_pair (by nofun))).power _).join
      (((reg_pick _ _ (by nofun)).power _).power _)).join
      (Open.regular_each _ _ (reg_plus b idx _ _ (by nofun))) |>.join
      (Open.regular_each _ _ (reg_minus b idx _ _)))

theorem regular_lhs [Fintype W] (h : Proper b) : (lhs b idx).Regular := by
  apply reg_lead
  · exact inj_tri (by decide) (by decide) (by decide)
  · exact (((reg_diag b _).join (reg_single (inj_pair (by decide)))).join
      (reg_single (inj_pair (by decide)))).join ((reg_row b idx h _).power _)

theorem regular_rhs : (rhs b idx).Regular := by
  apply reg_lead
  · exact inj_tri (by decide) (by decide) (by decide)
  · have sq : (rSquare (2 : Fin 3)).Regular := by unfold rSquare; regular_scope
    exact (((reg_diag b _).join sq).join ((reg_diag b _).power _)).join (reg_right b idx _)

#print axioms layout
#print axioms regular_lhs
#print axioms regular_rhs
end
end Bag.Effective.Mesh.Grid
