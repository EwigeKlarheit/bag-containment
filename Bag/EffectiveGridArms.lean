import Bag.EffectiveGridPrint

/- Arity-specific pieces of the right query. Only the multiplicities,
   word lengths and copy numbers vary.  The fold over a power allocates
   independent private variables at each occurrence. -/
namespace Bag.Effective.Mesh.Grid.Printer
open Raw
open Flat (Names Piece Term prints front bury join)
open scoped Classical
noncomputable section
variable {V I W : Type} (u : Names V) (t r z : V)

def pText (n : ℕ) := head u (P1 t z) (pw (fixed u (single (P0 t z))) (2*n))
def nText (n : ℕ) := head u (N1 r z) (pw (fixed u (single (N0 r z))) (2*n))

def chainText (n : ℕ) :=
  bury (head (front u) (N1 (.inl r) (.inr ()))
    (join (pw (fixed (front u) (single (N0 (.inl r) (.inr ())))) (2*n))
      (bury (nText (front (front u)) (.inr ()) (.inl (.inr ())) n))))

def plusText (k : ℕ) (l : List ℕ) :=
  let p := pText (front u) (.inl t) (.inr ()) (nodeTag l)
  join (join (bury p)
    (pw (bury (head (front u) (M (.inl r) (.inl t) (.inr ())) p)) (k-1)))
    (pw (pw (fixed u (rPull t r)) l.length) k)

def minusText (k : ℕ) (l : List ℕ) :=
  join (join (chainText u r (nodeTag l))
    (pw (bury (nText (front u) (.inl r) (.inr ()) (nodeTag l))) (k-2)))
    (pw (join (fixed u (bind (single (B (.inl t) (.inr ())))))
      (pw (fixed u (rPush r)) l.length)) k)

def diagText (n : ℕ) :=
  bury (head (front u) (T (.inl t) (.inr ()))
    (pw (fixed (front u) (rPick (.inl t) (.inr ()))) n))

def rootsText (s : Sheet) :=
  let n := s.2.2.length
  head u (T t r)
    (join (join (join (pw (fixed u (single (T t r))) n)
      (pw (pw (fixed u (rPick t r)) s.1.length) (n+1)))
      ((s.2.1.map (plusText u t r (n+1))).foldr join Flat.blank))
      ((s.2.2.map (minusText u t r (n+1))).foldr join Flat.blank))

def rightText (s : Sheet) := bury (rootsText (front u) (.inl t) (.inr ()) s)

variable (b : Plan I W) (f : I → ℕ)

theorem p_ok (l : List I) :
    prints schema u (rP (idx b) t z l) (pText u t z (idx b l)) :=
  head_ok _ (pw_ok (fixed_ok _ _) _)

theorem n_ok (l : List I) :
    prints schema u (rN (idx b) r z l) (nText u r z (idx b l)) :=
  head_ok _ (pw_ok (fixed_ok _ _) _)

theorem chain_ok (l : List I) :
    prints schema u (rChain (idx b) r l) (chainText u r (idx b l)) :=
  bind_ok (head_ok _ ((pw_ok (fixed_ok _ _) _).join (bind_ok (n_ok _ _ _ b _))))

theorem plus_ok (h : Tags b f) (l : List I) (hl : l ∈ b.pos) :
    prints schema u (rPlus b (idx b) t r l) (plusText u t r b.copies (l.map f)) := by
  have e : idx b l = nodeTag (l.map f) := h.node l (.inr (.inl hl))
  simp only [plusText, ←e, List.length_map]
  have a := p_ok (front u) (.inl t) (.inr ()) b l
  exact ((bind_ok a).join (pw_ok (bind_ok (head_ok _ a)) _)).join
    (pw_ok (pw_ok (fixed_ok _ _) _) _)

theorem minus_ok (h : Tags b f) (l : List I) (hl : l ∈ b.neg) :
    prints schema u (rMinus b (idx b) t r l) (minusText u t r b.copies (l.map f)) := by
  have e : idx b l = nodeTag (l.map f) := h.node l (.inr (.inr ⟨l,hl,List.suffix_refl _⟩))
  simp only [minusText, ←e, List.length_map]
  exact ((chain_ok u r b l).join (pw_ok (bind_ok (n_ok _ _ _ b l)) _)).join
    (pw_ok ((fixed_ok _ _).join (pw_ok (fixed_ok _ _) _)) _)

theorem diag_ok :
    prints schema u (rDiag b t) (diagText u t (input b f).1.length) := by
  simp only [input, Flat.names,List.length_map]
  exact bind_ok (head_ok _ (pw_ok (fixed_ok _ _) _))

theorem roots_ok (h : Tags b f) :
    prints schema u (rRoots b (idx b) t r) (rootsText u t r (input b f)) := by
  simp only [rootsText, input, Flat.names,List.length_map,List.map_map,Function.comp_def]
  exact head_ok _ ((((pw_ok (fixed_ok _ _) _).join (pw_ok (pw_ok (fixed_ok _ _) _) _)).join
    (each_ok _ _ _ (plus_ok u t r b f h))).join (each_ok _ _ _ (minus_ok u t r b f h)))

theorem right_ok (h : Tags b f) :
    prints schema u (rRight b (idx b) t) (rightText u t (input b f)) :=
  bind_ok (roots_ok _ _ _ b f h)

theorem pr_pText : Primrec (pText u t z) :=
  (pr_head _ _).comp (pr_pw.comp (Primrec.const _)
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))

theorem pr_nText : Primrec (nText u r z) :=
  (pr_head _ _).comp (pr_pw.comp (Primrec.const _)
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))

theorem pr_chainText : Primrec (chainText u r) :=
  Flat.pr_bury.comp ((pr_head _ _).comp (Flat.pr_join.comp
    (pr_pw.comp (Primrec.const _) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
    (Flat.pr_bury.comp (pr_nText _ _ _))))

theorem pr_plusText : Primrec₂ (plusText u t r) := by
  have p : Primrec fun a : ℕ × List ℕ =>
      pText (front u) (.inl t) (.inr ()) (nodeTag a.2) :=
    (pr_pText _ _ _).comp (pr_nodeTag.comp Primrec.snd)
  exact .mk <| Flat.pr_join.comp
    (Flat.pr_join.comp (Flat.pr_bury.comp p)
      (pr_pw.comp (Flat.pr_bury.comp ((pr_head _ _).comp p))
        (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))))
    (pr_pw.comp (pr_pw.comp (Primrec.const _) (Primrec.list_length.comp Primrec.snd)) Primrec.fst)

theorem pr_minusText : Primrec₂ (minusText u t r) :=
  .mk <| Flat.pr_join.comp
    (Flat.pr_join.comp ((pr_chainText _ _).comp (pr_nodeTag.comp Primrec.snd))
      (pr_pw.comp (Flat.pr_bury.comp ((pr_nText _ _ _).comp (pr_nodeTag.comp Primrec.snd)))
        (Primrec.nat_sub.comp Primrec.fst (Primrec.const 2))))
    (pr_pw.comp (Flat.pr_join.comp (Primrec.const _)
      (pr_pw.comp (Primrec.const _) (Primrec.list_length.comp Primrec.snd))) Primrec.fst)

theorem pr_diagText : Primrec (diagText u t) :=
  Flat.pr_bury.comp ((pr_head _ _).comp (pr_pw.comp (Primrec.const _) Primrec.id))

theorem pr_negLen : Primrec (fun s : Sheet => s.2.2.length) :=
  Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)

theorem pr_copies : Primrec (fun s : Sheet => s.2.2.length + 1) :=
  Primrec.succ.comp pr_negLen

theorem pr_rootsText : Primrec (rootsText u t r) :=
  (pr_head _ _).comp
    (Flat.pr_join.comp
      (Flat.pr_join.comp
        (Flat.pr_join.comp (pr_pw.comp (Primrec.const _) pr_negLen)
          (pr_pw.comp (pr_pw.comp (Primrec.const _) (Primrec.list_length.comp Primrec.fst))
            pr_copies))
        (Flat.pr_fold.comp (Primrec.list_map (Primrec.fst.comp Primrec.snd)
          ((pr_plusText _ _ _).comp (pr_copies.comp Primrec.fst) Primrec.snd).to₂)))
      (Flat.pr_fold.comp (Primrec.list_map (Primrec.snd.comp Primrec.snd)
        ((pr_minusText _ _ _).comp (pr_copies.comp Primrec.fst) Primrec.snd).to₂)))

theorem pr_rightText : Primrec (rightText u t) :=
  Flat.pr_bury.comp (pr_rootsText _ _ _)

#print axioms right_ok
#print axioms pr_rightText
end
end Bag.Effective.Mesh.Grid.Printer
