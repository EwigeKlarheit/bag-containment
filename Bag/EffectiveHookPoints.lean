import Bag.EffectiveHookShape

namespace Bag.Effective.Sel
open Raw
noncomputable section
variable {R V W : Type} {a : R → Type}

def pegs (g : Open (ar a) V) := g.body.filterMap marker

theorem moved (l : Body (ar a) V) (f : V → W) :
    (l.map (Atom.rename f)).filterMap marker = (l.filterMap marker).map f := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [List.map_cons,List.filterMap_cons,List.filterMap_cons,ih]
    rcases u with ⟨(_|_)|_,k⟩ <;> rfl

theorem join_pegs (u v : Open (ar a) V) :
    pegs (u.join v) =
      (pegs u).map (Sum.map id Sum.inl) ++ (pegs v).map (Sum.map id Sum.inr) := by
  simp only [pegs,Open.join,List.filterMap_append,moved]

theorem copy_pegs (u v : V) (q : CQ a) : pegs (copy u v q) = [] := by
  simp only [pegs,copy,List.filterMap_map]
  apply List.filterMap_eq_nil_iff.mpr
  intros; rfl

variable (q p : CQ a)

theorem points_Q : (points (Q q p)).Nodup := by
  change (pegs (((common q p false true).join (weight false)).join (copy false true q))).Nodup
  simp only [common,join_pegs,copy_pegs]
  exact List.nodup_cons.mpr ⟨(by intro h; have e := List.mem_singleton.mp h; cases e),List.nodup_singleton _⟩

theorem points_P : (points (P' q p)).Nodup := by
  let t := some false
  let b := some true
  change (pegs ((((common q p t b).join (weight none)).join (copy none b p)).join
    ((copy t none q).power 2))).Nodup
  simp only [common,Open.power,join_pegs,copy_pegs]
  exact List.nodup_cons.mpr ⟨(by intro h; have e := List.mem_singleton.mp h; cases e),List.nodup_singleton _⟩

#print axioms points_Q
#print axioms points_P
end
end Bag.Effective.Sel
