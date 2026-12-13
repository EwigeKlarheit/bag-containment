import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Bag

/- An information algebra. For random variables, ⊔ means taking the two
   variables together, modulo order, redundant repetitions and nesting. -/
class Info (α : Type*) [SemilatticeSup α] [OrderBot α] where
  H : α → ℝ
  zero : H ⊥ = 0
  mono : ∀ {x y}, x ≤ y → H x ≤ H y
  sub : ∀ a b c, H (a ⊔ b ⊔ c) + H c ≤ H (a ⊔ c) + H (b ⊔ c)

export Info (H)

variable {α : Type*} [SemilatticeSup α] [OrderBot α] [Info α]

def C (a b : α) : ℝ := H (a ⊔ b) - H b
def I (a b : α) : ℝ := H a + H b - H (a ⊔ b)
def J (a b c : α) : ℝ := H (a ⊔ c) + H (b ⊔ c) - H (a ⊔ b ⊔ c) - H c

/-- The fragment of the copy and Ahlswede–Körner extension used here.
    See notes/II/transport.md section 1 and the scope document. -/
class Extract (α : Type*) [SemilatticeSup α] [OrderBot α] [Info α] where
  make : ∀ (a b z : α), ∃ x : α, H x = I (a ⊔ b) z ∧
    C x a = J b z a ∧ C x b = J a z b

macro "canon" : tactic => `(tactic|
  simp only [C, I, J, bot_sup_eq, sup_bot_eq, Info.zero, sup_assoc,
    sup_left_comm, sup_comm, sup_idem, sup_left_idem] at *)

theorem h0 (a : α) : 0 ≤ H a := by
  have p := Info.mono (bot_le : ⊥ ≤ a)
  rwa [Info.zero] at p
theorem c0 (a b : α) : 0 ≤ C a b := sub_nonneg.mpr (Info.mono le_sup_right)
theorem i0 (a b : α) : 0 ≤ I a b := by
  have p := Info.sub a b ⊥
  canon
  linarith
theorem j0 (a b c : α) : 0 ≤ J a b c := by
  unfold J
  linarith only [Info.sub a b c]

theorem subadd (a b : α) : H (a ⊔ b) ≤ H a + H b := sub_nonneg.mp (i0 a b)
theorem che (a b : α) : C a b ≤ H a := by unfold C; linarith only [subadd a b]
theorem c_mono {a b c : α} (p : a ≤ b) : C a c ≤ C b c := by
  unfold C
  linarith only [Info.mono (sup_le_sup p le_rfl : a ⊔ c ≤ b ⊔ c)]

theorem h_eq (a b : α) : H (a ⊔ b) = H b + C a b := by unfold C; ring
theorem i_eq (a b : α) : I a b = H a - C a b := by unfold I C; ring
theorem j_eq (a b c : α) : J a b c = C a c - C a (b ⊔ c) := by canon; ring
theorem i_sym (a b : α) : I a b = I b a := by canon; ring
theorem j_sym (a b c : α) : J a b c = J b a c := by canon; ring
theorem c_ant {a b c : α} (p : b ≤ c) : C a c ≤ C a b := by
  have r := j0 a c b
  rw [j_eq, sup_eq_left.mpr p] at r
  exact sub_nonneg.mp r
theorem c_add (a b c : α) : C (a ⊔ b) c = C b c + C a (b ⊔ c) := by canon; ring
theorem c_sub (a b c : α) : C (a ⊔ b) c ≤ C a c + C b c := by
  rw [c_add]; linarith only [c_ant (a:=a) (le_sup_right : c ≤ b ⊔ c)]
theorem c_via (a b c : α) : C a c ≤ C b c + C a (b ⊔ c) := by
  rw [← c_add]; exact c_mono le_sup_left
theorem c_tri (a b c : α) : C a c ≤ C a b + C b c := by
  linarith only [c_via a b c, c_ant (a:=a) (le_sup_left : b ≤ b ⊔ c)]

theorem c_self (a b : α) : C a (a ⊔ b) = 0 := by canon; ring
theorem c_bot (a : α) : C a ⊥ = H a := by canon; ring

theorem jc (a b c : α) : J a b c ≤ C a c := by
  rw [j_eq]; exact sub_le_self _ (c0 _ _)
theorem jh (a b c : α) : J a b c ≤ H a := (jc _ _ _).trans (che _ _)
theorem j_chain (a b c d : α) : J (a ⊔ b) c d = J b c d + J a c (b ⊔ d) := by
  canon; ring
theorem i_chain (a b c : α) : I (a ⊔ b) c = I b c + J a c b := by canon; ring
theorem j_extra (a b c d : α) : J a b (c ⊔ d) ≤ J a b d + J c b (a ⊔ d) := by
  have h₁ := j_chain a c b d
  have h₂ := j_chain c a b d
  rw [sup_comm c a] at h₂
  linarith only [h₁,h₂,j0 c b d]
theorem j_cut (a b c d : α) : J a b (c ⊔ d) ≤ J (a ⊔ c) b d := by
  rw [j_chain]; exact le_add_of_nonneg_left (j0 _ _ _)
theorem i_cut (a b c : α) : J a b c ≤ I (a ⊔ c) b := by
  rw [i_chain]; exact le_add_of_nonneg_left (i0 _ _)
theorem j_grow (a b c d : α) : J a b d ≤ J (a ⊔ c) b d := by
  rw [sup_comm a c, j_chain]; exact le_add_of_nonneg_right (j0 _ _ _)
theorem i_grow (a b c : α) : I a b ≤ I (a ⊔ c) b := by
  rw [sup_comm a c, i_chain]; exact le_add_of_nonneg_right (j0 _ _ _)
theorem j_via (a b c d : α) : J a b d ≤ J c b d + C a c := by
  have p := j_grow a b c d
  rw [j_chain] at p
  linarith only [p, jc a b (c ⊔ d), c_ant (a:=a) (le_sup_left : c ≤ c ⊔ d)]
theorem i_via (a b c : α) : I a b ≤ I c b + C a c := by
  have p := i_grow a b c
  rw [i_chain] at p
  linarith only [p, jc a b c]

/-- Equation (64). -/
theorem prune (a b f s u : α) : C a (b ⊔ s) ≤ C a (b ⊔ f) + J u f s + C (a ⊔ b) u := by
  have p := j_cut a f b s
  have t := j_via (a ⊔ b) f u s
  rw [j_eq] at p
  have r := c_ant (a:=a) (show b ⊔ f ≤ f ⊔ (b ⊔ s) from
    sup_le (le_sup_of_le_right le_sup_left) le_sup_left)
  linarith only [p,t,r]

theorem prune₀ (a f s u : α) : C a s ≤ C a f + J u f s + C a u := by
  simpa only [bot_sup_eq, sup_bot_eq] using prune a ⊥ f s u

theorem drop_side (a b c f u : α) :
    J a b f ≤ C c f + J a b c + J u f c + C (a ⊔ b) u := by
  have p := j_extra a b f c
  have k := j_cut b f a c
  rw [j_sym f b] at p
  rw [sup_comm b a] at k
  have r := j_via (a ⊔ b) f u c
  have s := j_grow b a c f
  rw [j_chain, j_sym b a f, j_sym b a (c ⊔ f), sup_comm c f] at s
  linarith only [p,k,r,s,jc c a f]

theorem pass (a b x y c : α) :
    J a b c ≤ J x y c + C a (x ⊔ c) + C b (y ⊔ c) := by
  have p := j_grow a b x c
  rw [j_chain] at p
  have q := j_grow b x y c
  rw [j_chain, j_sym b x c, j_sym y x c] at q
  linarith only [p,q,jc a b (x ⊔ c), jc b x (y ⊔ c)]

theorem c_le {a b : α} (p : a ≤ b) : C a b ≤ 0 := by
  unfold C; rw [sup_eq_right.mpr p]; simp

theorem c_collect {a b u : α} {r s : ℝ} (p : C a u ≤ r) (q : C b u ≤ s) :
    C (a ⊔ b) u ≤ r + s := (c_sub ..).trans (add_le_add p q)

theorem h_collect {a b : α} {r s : ℝ} (p : H a ≤ r) (q : H b ≤ s) :
    H (a ⊔ b) ≤ r + s := (subadd ..).trans (add_le_add p q)

theorem j_small (u f s : α) :
    J u f s ≤ H f - C f u - H s + C s f + C s u := by
  have h := c0 s (u ⊔ f)
  canon
  linarith only [h]

theorem i_more (x y u : α) : I x y ≤ I x u + C y u := by
  rw [i_sym x y, i_sym x u]; exact i_via _ _ _
theorem c_pad {a b c : α} {w : ℝ} (p : C a b ≤ w) (t : b ≤ c) :
    C a c ≤ w := (c_ant t).trans p
theorem c_hop {a b c : α} {r s : ℝ} (p : C a b ≤ r) (q : C b c ≤ s) :
    C a c ≤ r + s := (c_tri ..).trans (add_le_add p q)
theorem c_push {a b c : α} {r : ℝ} (p : C a b ≤ r) :
    C a (b ⊔ c) ≤ r := c_pad p le_sup_left
theorem c_push' {a b c : α} {r : ℝ} (p : C a b ≤ r) :
    C a (c ⊔ b) ≤ r := c_pad p le_sup_right
theorem h_lower {a : α} {r : ℝ} (h : r ≤ H a) : r ≤ C a ⊥ := by rwa [c_bot]

/-- The generic shortcut estimate used with concrete paths and ladders. -/
theorem shortcut {a b f s u : α} {F L S U V Y W : ℝ}
    (hf : H f ≤ F) (lf : L ≤ C f u) (ls : S ≤ H s) (hs : C s u ≤ U)
    (hfs : C s f ≤ V) (hy : C (a ⊔ b) u ≤ Y) (hw : C a (b ⊔ f) ≤ W) :
    C a (b ⊔ s) ≤ W + (F-L-S+V+U) + Y := by
  linarith only [prune a b f s u, j_small u f s, hf, lf, ls, hs, hfs, hy, hw]

theorem shortcut₀ {a f s u : α} {F L S U V Y W : ℝ}
    (hf : H f ≤ F) (lf : L ≤ C f u) (ls : S ≤ H s) (hs : C s u ≤ U)
    (hfs : C s f ≤ V) (hy : C a u ≤ Y) (hw : C a f ≤ W) :
    C a s ≤ W + (F-L-S+V+U) + Y := by
  linarith only [prune₀ a f s u, j_small u f s, hf, lf, ls, hs, hfs, hy, hw]

end Bag
