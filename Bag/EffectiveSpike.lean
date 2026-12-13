import Bag.EffectiveNetwork

/- A weighted sink attached at level one is invisible to every complete
   arm. Shared ordinary out-neighbours cannot encode a second such sink. -/
namespace Bag.Raw.Corridor.Network
open scoped Classical
noncomputable section
variable {A B T : Type} {n : ℕ}
variable (s : Network A B T n)
local notation "N" => Node A B T n

theorem src_eq {x y : A} {z : N} (u : s.edge (.inl x) z) (v : s.edge (.inl y) z) :
    x = y := by
  have r : rank z = 1 := by
    obtain ⟨t,i,hi,e,_⟩ := u
    have p := (s.at_formula t i (by omega)).2
    have q := (s.at_formula t (i+1) hi).2
    have : rank (.inl x : N) = 0 := rfl
    rcases e with ⟨e,rfl⟩|⟨rfl,e⟩ <;> rw [e] at this <;> omega
  obtain ⟨t,e,f⟩ := s.locate _ _ 0 u _ _ (.inl ⟨rfl,rfl⟩) rfl r
  obtain ⟨u,e',f'⟩ := s.locate _ _ 0 v _ _ (.inl ⟨rfl,rfl⟩) rfl r
  obtain rfl := s.at_inj t u 1 (by omega) (by omega) (f.symm.trans f')
  exact Sum.inl.inj (e.trans e'.symm)

variable (w : A → ℕ)

def mass : Option N → Option N → ℕ
  | some u, some v => if s.edge u v then 1 else 0
  | some (.inl x), none => w x
  | _, _ => 0

def spike : Input binary (Option N) := fun _ x => s.mass w (x false) (x true)

def layer : Option N → ℕ
  | none => 1
  | some v => s.lvl v

theorem asc : ∀ u v, s.mass w u v ≠ 0 → s.layer v = s.layer u + 1 := by
  rintro (_|(_|_)) (_|_) h <;> first | rfl | exact (h rfl).elim |
    simp only [layer]; apply s.directed; by_contra e; exact h (if_neg e)

theorem no_sink (P : Path n) (x : ℕ → Option N)
    (h : Walk P x (fun u v => s.mass w u v ≠ 0)) :
    ∀ i, i ≤ n+2 → x i ≠ none := by
  have l := respect s.layer (by rintro (_|v); exact (show 1 ≤ 4 by decide); exact (s.bounds v).1)
    (s.asc w) P x h
  intro i hi e
  have k : P.lvl i = 1 := (l i hi).symm.trans (by rw [e]; rfl)
  have lt : i < n+2 := by
    by_contra! hn
    rw [show i = n+2 by omega,P.last] at k
    omega
  have pos : 0 < P.lvl (i+1) := by
    by_cases q : i = n+1
    · rw [q,P.last]; decide
    exact (P.inside i (by omega)).1
  have := P.slope i lt
  specialize h i lt
  rw [Step,if_pos (by omega),e] at h
  exact h rfl

theorem wt_away (P : Path n) (f : Bool ⊕ Fin (n+1) → Option N)
    (h : Body.wt (arm P).body (s.spike w) f ≠ 0) :
    ∀ i, f i ∈ Set.range some := by
  have hw : Walk P (f ∘ varAt n) (fun u v => s.mass w u v ≠ 0) := by
    intro i hi
    have nz : s.spike w () (f ∘ (arc P i).args) ≠ 0 := by
      intro z
      exact h (List.prod_eq_zero_iff.mpr (List.mem_map.mpr
        ⟨arc P i,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,z⟩))
    by_cases e : P.lvl i < P.lvl (i+1) <;> simpa [spike,arc,Step,e] using nz
  have away := s.no_sink w P _ hw
  intro i
  suffices f i ≠ none by cases e : f i with
    | none => exact (this e).elim
    | some x => exact ⟨x,rfl⟩
  rcases i with (_|_)|i
  · simpa using away 0 (by omega)
  · simpa using away (n+2) le_rfl
  · simpa using away (i.val+1) (by omega)

variable [Fintype A] [Fintype B] [Fintype T]
theorem spike_arm (P : Path n) (x : Bool → N) :
    (arm P).eval (s.spike w) (some ∘ x) = (arm P).eval (netDB s) x := by
  symm
  refine Fintype.sum_of_injective (fun y : (arm P).Y → N => some ∘ y)
    (fun x y e => funext fun i => Option.some.inj (congrFun e i)) _ _ ?_ ?_
  · intro y hy
    by_contra h
    have r (i : (arm P).Y) : y i ∈ Set.range some :=
      s.wt_away w P (Sum.elim (some ∘ x) y) h (.inr i)
    choose z hz using r
    exact hy ⟨z,funext hz⟩
  · intro y
    rw [show Sum.elim (some ∘ x) (some ∘ y) = some ∘ Sum.elim x y by funext i; cases i <;> rfl]
    rfl

theorem spike_ends (P : Path n) (x : Bool → Option N)
    (h : (arm P).eval (s.spike w) x ≠ 0) (i : Bool) :
    x i ∈ Set.range some := by
  by_contra e
  exact h (Finset.sum_eq_zero (fun y _ => by
    by_contra ne
    exact e (s.wt_away w P (Sum.elim x y) ne (.inl i))))

#print axioms spike_arm
#print axioms spike_ends
end
end Bag.Raw.Corridor.Network
