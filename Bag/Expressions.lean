import Bag.Expansion

namespace Bag
noncomputable section
open scoped Classical
open Form Finset
namespace Expand
variable {I σ : Type} {p : ℕ}

def pair (f : Ix → Ix → Form I) :=
  addAll fun i => addAll fun j => check (i≠j) (f i j)
def triple (f : Ix → Ix → Ix → Form I) :=
  addAll fun i => addAll fun j => addAll fun k =>
    check (i≠j) (check (i≠k) (check (j≠k) (f i j k)))
def quad (f : Ix → Ix → Ix → Ix → Form I) :=
  addAll fun i => addAll fun h => addAll fun l => addAll fun j =>
    check (i≠h) (check (i≠l) (check (i≠j)
      (check (h≠l) (check (h≠j) (check (l≠j) (f i h l j))))))

def c (a : I) (B : Finset I) := piece (insert a B) ⊞ₑ negation (piece B)
def mi (a b : I) := piece {a} ⊞ₑ piece {b} ⊞ₑ negation (piece {a,b})
def cm (a b t : I) :=
  piece {a,t} ⊞ₑ piece {b,t} ⊞ₑ negation (piece {a,b,t}) ⊞ₑ negation (piece {t})
def tc (u : Ix → I) :=
  (addAll fun i => piece {u i}) ⊞ₑ negation (piece (univ.image u))
def move (G : Arr I) (Y Z : Ix → I) :=
  pair fun i j => c (Y j) {Z i,G i j}

variable (l : Labels I)
def sym (i j : Ix) := l.unit (min i j) (max i j)
def quality (A : Arr I) :=
  (pair fun i j => c (A i j) {l.x i,l.x j} ⊞ₑ c (l.x i) {A i j,l.x j} ⊞ₑ
    c (l.x j) {A i j,l.x i} ⊞ₑ mi (A i j) (l.x i) ⊞ₑ mi (A i j) (l.x j)) ⊞ₑ
  (triple fun i j k => c (A i k) {sym l i j,A j k} ⊞ₑ c (A i k) {A i j,sym l j k})

def origin :=
  tc l.x ⊞ₑ quality l (sym l) ⊞ₑ quality l l.T ⊞ₑ quality l l.T₂ ⊞ₑ quality l l.T₃ ⊞ₑ
    (triple fun i j k => c (l.T₂ i k) {l.T i j,l.T j k}) ⊞ₑ
    (quad fun i h u j => c (l.T₃ i j) {l.T i h,l.T h u,l.T u j})

def localCost (V : Ix → I) := addAll fun i => c (V i) {l.x i}
def readCost (D : Fin p → Ix → I) (pos : 0 < p) :=
  (addAll fun j => localCost l (D j)) ⊞ₑ (addAll fun i => c (l.Z i) {D ⟨0,pos⟩ i})
def src : Action → Arr I
  | .dec₂ => l.T₂
  | .dec₃ => l.T₃
  | _ => l.T
def dst : Action → Arr I
  | .inc₂ => l.T₂
  | .inc₃ => l.T₃
  | _ => l.T
def cross (a : Action) (z : Bool) :=
  quality l (l.G a z) ⊞ₑ
    (quad fun i h u j => c (dst l a i j) {l.G a z i h,src l a h u,l.G a z j u})
def stable :=
  localCost l l.Z ⊞ₑ readCost l l.D₂ (by decide) ⊞ₑ readCost l l.D₃ (by decide) ⊞ₑ
    (addAll fun a => addAll fun z => cross l a z)
def turn (D : Fin p → Ix → I) := addAll fun j => move l.T (D j) (D (succR j))
def border :=
  turn l l.D₂ ⊞ₑ turn l l.D₃ ⊞ₑ (addAll fun a => addAll fun z => move (l.G a z) l.Z l.Z)
def chip := origin l ⊞ₑ stable l ⊞ₑ border l

variable (v : Values σ I)
def lane (s : σ) (j z : Bool) (a : Action) (d : σ) :=
  localCost v.toLabels (v.R s j z) ⊞ₑ move (v.G a z) (v.Y s j) (v.R s j z) ⊞ₑ
    (addAll fun i => c (v.R s j z i) {v.X d i})
def outcome (s : σ) (j : Bool) (a : Action) (d : σ) :=
  localCost v.toLabels (v.Y s j) ⊞ₑ lane v s j false a d ⊞ₑ lane v s j true a d ⊞ₑ
    (addAll fun i => mi (v.R s j false i) (v.R s j true i))
def direct (s : σ) (a : Action) (d : σ) :=
  outcome v s false a d ⊞ₑ (addAll fun i => c (v.X s i) {v.Y s false i})
def branch (s : σ) (a : Action) (d k : σ) (D : Fin p → Ix → I) :=
  outcome v s false .stay d ⊞ₑ outcome v s true a k ⊞ₑ
    (addAll fun i => c (v.X s i) {v.Y s false i,v.Y s true i}) ⊞ₑ
    (addAll fun j => addAll fun i =>
      if j.val = 0 then cm (v.Y s false i) (D j i) (v.Y s true i)
      else cm (v.Y s true i) (D j i) (v.Y s false i))
def instruction (s : σ) : Ins σ → Form I
  | .halt => nil
  | .stay d => direct v s .stay d
  | .add₂ d => direct v s .inc₂ d
  | .add₃ d => direct v s .inc₃ d
  | .test₂ d k => branch v s .dec₂ d k v.D₂
  | .test₃ d k => branch v s .dec₃ d k v.D₃
def penalty [Fintype σ] (prog : σ → Ins σ) :=
  chip v.toLabels ⊞ₑ addAll fun s => localCost v.toLabels (v.X s) ⊞ₑ instruction v s (prog s)
def signal (s : σ) := cm (v.X s 0) (v.Z 1) (v.T 0 1)

end Expand

variable {σ : Type} [Fintype σ]
def compile (prog : σ → Ins σ) (s : σ) (k : ℕ := 10^30) : Form (Letter (St σ)) :=
  (times k (Expand.penalty (letters _) (slow prog)) ⊞ₑ
    negation (Expand.signal (letters _) (s,0))).trim

end
end Bag
