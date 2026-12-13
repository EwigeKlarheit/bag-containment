import Bag.EffectiveLists

namespace Bag.Effective.FiniteSearch
open Finset
noncomputable section
variable {K A B : Type}

theorem exists_re [Primcodable A] [Primcodable B] {p : A → B → Prop}
    [DecidableRel p] (hp : PrimrecRel p) : REPred (fun a => ∃ b, p a b) := by
  let f (a : A) (i : ℕ) := (Encodable.decode (α:=B) i).bind
    (fun b => if p a b then some () else none)
  have hf : Primrec₂ f := by
    have k : Primrec (fun x : (A × ℕ) × B =>
        if p x.1.1 x.2 then some () else none) :=
      Primrec.ite (hp.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.const _) (Primrec.const _)
    exact .mk ((Primrec.option_casesOn (Primrec.decode.comp Primrec.snd)
      (Primrec.const none) k.to₂).of_eq fun x => by
        unfold f
        cases Encodable.decode (α:=B) x.2 <;> rfl)
  refine (Partrec.rfindOpt hf.to_comp).dom_re.of_eq fun a => ?_
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨i,_,h⟩
    unfold f at h
    cases ee : Encodable.decode (α:=B) i with
    | none => simp [ee] at h
    | some b =>
      by_cases q : p a b
      · exact ⟨b,q⟩
      · simp [ee,q] at h
  · rintro ⟨b,h⟩
    exact ⟨Encodable.encode b,(),by simp [f,h]⟩

abbrev Table (K : Type) := List (K × ℕ)

def look [DecidableEq K] (l : Table K) (k : K) :=
  l.foldr (fun p v => if p.1 = k then p.2 else v) 0

theorem pr_look [Primcodable K] [DecidableEq K] : Primrec₂ (look (K:=K)) :=
  .mk <| Primrec.list_foldr Primrec.fst (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst)) (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

theorem lookup [DecidableEq K] {f : A → K} (inj : Function.Injective f)
    (g : A → ℕ) (l : List A) {v : A} (h : v ∈ l) :
    look (l.map (fun a => (f a,g a))) (f v) = g v := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases e : a = v
    · subst a; simp [look]
    · have ne : f a ≠ f v := inj.ne e
      have b := ih (by simpa [Ne.symm e] using h)
      simpa only [look,List.map_cons,List.foldr_cons,if_neg ne] using b

theorem pr_prod : Primrec (fun l : List ℕ => l.prod) := by
  simp only [List.prod_eq_foldr]
  exact Primrec.list_foldr Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

theorem pr_sum : Primrec (fun l : List ℕ => l.sum) := by
  simp only [List.sum_eq_foldr]
  exact Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

def enums (l : List K) (n : ℕ) : List (Table K) :=
  l.foldr (fun k xs => (List.range n).flatMap fun j => xs.map (fun x => (k,j) :: x)) [[]]

theorem pr_enums [Primcodable K] : Primrec₂ (enums (K:=K)) := by
  let step (p : List K × ℕ) (y : K × List (Table K)) :=
    (List.range p.2).flatMap fun j => y.2.map (fun x => (y.1,j) :: x)
  have h : Primrec₂ step := by
    refine .mk <| Primrec.list_flatMap (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst)) ?_
    refine .mk <| Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) ?_
    exact .mk <| Primrec.list_cons.comp
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
      (Primrec.snd.comp Primrec.fst)) Primrec.snd
  exact .mk (Primrec.list_foldr Primrec.fst (Primrec.const [[]]) h)

theorem enums_nodup (l : List K) (n : ℕ) : (enums l n).Nodup := by
  induction l with
  | nil => simp [enums]
  | cons a l ih =>
    rw [enums,List.foldr_cons,List.nodup_flatMap]
    refine ⟨fun i _ => ih.map (fun _ _ e => (List.cons.inj e).2),?_⟩
    apply (List.nodup_range (n:=n)).imp
    intro i j ne v hv gv
    obtain ⟨x,_,hx⟩ := List.mem_map.mp hv
    obtain ⟨y,_,hy⟩ := List.mem_map.mp gv
    exact ne (congrArg Prod.snd (List.cons.inj (hx.trans hy.symm)).1)

#print axioms exists_re
#print axioms pr_enums
end
end Bag.Effective.FiniteSearch
