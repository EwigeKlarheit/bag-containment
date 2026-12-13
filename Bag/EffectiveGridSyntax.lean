import Bag.EffectiveGrid

/- Products concatenate actual occurrence lists, including repetitions.
   A bind moves a tuple of local names into the private summation. -/
namespace Bag.Effective.Mesh.Grid
open Raw
open scoped Classical
noncomputable section

variable {V J I W : Type}

def bind [Fintype J] (q : Open ar (V ⊕ J)) : Open ar V where
  Y := J ⊕ q.Y
  body := q.body.map (Atom.rename (Equiv.sumAssoc V J q.Y))

def lead (u : Atom ar V) (q : Open ar V) : Open ar V where
  Y := q.Y
  body := u.rename Sum.inl :: q.body

def single (u : Atom ar V) : Open ar V := lead u (Open.unit _ _)

def T (t r : V) : Atom ar V := ⟨.T,pair t r⟩
def M (r t z : V) : Atom ar V := ⟨.M,tri r t z⟩
def B (t x : V) : Atom ar V := ⟨.B,pair t x⟩
def G (z x : V) : Atom ar V := ⟨.G,pair z x⟩
def K (r a c : V) : Atom ar V := ⟨.K,tri r a c⟩
def L (a c z : V) : Atom ar V := ⟨.L,tri a c z⟩
def P0 (t z : V) : Atom ar V := ⟨.P0,pair t z⟩
def P1 (t z : V) : Atom ar V := ⟨.P1,pair t z⟩
def N0 (r z : V) : Atom ar V := ⟨.N0,pair r z⟩
def N1 (r z : V) : Atom ar V := ⟨.N1,pair r z⟩
def mark (t s c : V) : Atom ar V := ⟨.mark,tri t s c⟩
def factor (c v : V) : Atom ar V := ⟨.factor,pair c v⟩

variable (b : Plan I W) (idx : List I → ℕ)

def rLeaf (f : W → V) (t : V) (l : List I) : Body ar V :=
  let z := f (b.node l)
  (List.replicate (2 * idx l) (P0 t z) ++ [P1 t z]) ++
    l.map (fun i => G z (f (b.atom i)))

def rTree (f : W → V) (t r : V) : List I → Body ar V
  | [] => [B t (f (b.node []))]
  | i :: l =>
    let a := f (b.node l)
    let c := f (b.atom i)
    [K r a c, L a c (f (b.node (i::l)))] ++ rTree f t r l

def rTwig (f : W → V) (t r : V) (l : List I) : Body ar V :=
  let z := f (b.node l)
  (List.replicate (2 * idx l) (N0 r z) ++ [N1 r z]) ++ rTree b f t r l

def rBody (f : W → V) (t r : V) : Body ar V :=
  ([T t r] ++ b.names.seq.map (fun w => M r t (f w))) ++
    b.pos.flatMap (rLeaf b idx f t) ++ b.neg.flatMap (rTwig b idx f t r)

def rRow [Fintype W] (t : V) : Open ar V where
  Y := Unit ⊕ W
  body := rBody b idx (fun w => .inr (.inr w)) (.inl t) (.inr (.inl ()))

def rPick (t r : V) : Open ar V :=
  bind (single (M (.inl r) (.inl t) (.inr ())))

def rDiag (t : V) : Open ar V :=
  bind (lead (T (.inl t) (.inr ()))
    ((rPick (.inl t) (.inr ())).power b.names.seq.length))

def rPull (t r : V) : Open ar V :=
  bind (lead (M (.inl r) (.inl t) (.inr ()))
    (bind (single (G (.inl (.inr ())) (.inr ())))))

def rPush (r : V) : Open ar V :=
  bind (lead (K (.inl r) (.inr false) (.inr true))
    (bind (single (L (.inl (.inr false)) (.inl (.inr true)) (.inr ())))))

def rP (t z : V) (l : List I) : Open ar V :=
  lead (P1 t z) ((single (P0 t z)).power (2 * idx l))

def rN (r z : V) (l : List I) : Open ar V :=
  lead (N1 r z) ((single (N0 r z)).power (2 * idx l))

def rChain (r : V) (l : List I) : Open ar V :=
  bind (lead (N1 (.inl r) (.inr ()))
    (((single (N0 (.inl r) (.inr ()))).power (2 * idx l)).join
      (bind (rN idx (.inr ()) (.inl (.inr ())) l))))

def rPlus (t r : V) (l : List I) : Open ar V :=
  ((bind (rP idx (.inl t) (.inr ()) l)).join
    ((bind (lead (M (.inl r) (.inl t) (.inr ()))
      (rP idx (.inl t) (.inr ()) l))).power (b.copies - 1))).join
    (((rPull t r).power l.length).power b.copies)

def rMinus (t r : V) (l : List I) : Open ar V :=
  ((rChain idx r l).join
    ((bind (rN idx (.inl r) (.inr ()) l)).power (b.copies - 2))).join
    (((bind (single (B (.inl t) (.inr ())))).join
      ((rPush r).power l.length)).power b.copies)

def rRoots (t r : V) : Open ar V :=
  lead (T t r)
    (((((single (T t r)).power b.neg.length).join
      (((rPick t r).power b.names.seq.length).power b.copies)).join
      (Open.each (rPlus b idx t r) b.pos)).join
      (Open.each (rMinus b idx t r) b.neg))

def rRight (t : V) : Open ar V := bind (rRoots b idx (.inl t) (.inr ()))

def rSquare (c : V) : Open ar V :=
  bind (lead (factor (.inl c) (.inr ())) (single (factor (.inl c) (.inr ()))))

def lBranch [Fintype W] (t s c : V) : Open ar V :=
  (((rDiag b s).join (single (factor c t))).join (single (factor c s))).join
    ((rRow b idx t).power b.copies)

def rBranch (t s c : V) : Open ar V :=
  (((rDiag b s).join (rSquare c)).join ((rDiag b s).power b.copies)).join
    (rRight b idx t)

def lhs [Fintype W] : CQ ar := (lead (mark (0 : Fin 3) 1 2) (lBranch b idx 0 1 2)).close
def rhs : CQ ar := (lead (mark (0 : Fin 3) 1 2) (rBranch b idx 0 1 2)).close

#print axioms rhs
end
end Bag.Effective.Mesh.Grid
