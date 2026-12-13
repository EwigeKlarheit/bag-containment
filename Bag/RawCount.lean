import Bag.MarkedRaw

/- Counts are lengths of the actual expanded lists. No sharing of list
   entries or contraction of duplicate atoms is assumed. -/
namespace Bag.Raw
noncomputable section
namespace Open
variable {R P : Type} {ar : R → Type}

theorem count_join (q p : Open ar P) :
    (q.join p).body.length = q.body.length + p.body.length := by
  simp only [join,List.length_append,List.length_map]

theorem count_power (q : Open ar P) (n : ℕ) :
    (q.power n).body.length = n * q.body.length := by
  induction n with
  | zero => rw [power,zero_mul]; rfl
  | succ n ih => rw [power,count_join,ih,Nat.succ_mul,add_comm]

theorem count_each {J : Type} (f : J → Open ar P) (L : List J)
    (single : ∀ j, (f j).body.length = 1) :
    (each f L).body.length = L.length := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [each,count_join,single,ih,List.length_cons,add_comm]

theorem count_close [Fintype P] (q : Open ar P) : q.close.body.length = q.body.length := rfl

theorem count_fixed (q : CQ ar) : (fixed q).body.length = q.body.length :=
  List.length_map _

theorem count_fresh (P : Type) (q : CQ ar) : (fresh P q).body.length = q.body.length :=
  List.length_map _

end Open
variable {I : Type} [Fintype I] (F : Form I)

theorem count_base : (base F).body.length = F.pos.length + 1 := by
  simp only [base,center,List.length_cons,List.length_map]

theorem count_left :
    (left F).body.length = (F.neg.length + 1) * (F.pos.length + 1) := by
  rw [left,Open.count_close,Open.count_power,Open.count_fresh,count_base]
  rfl

theorem count_right :
    (right F).body.length = (left F).body.length + F.neg.length + F.pos.length := by
  have arms_count : (arms F).body.length = F.neg.length :=
    Open.count_each singleA F.neg (fun _ => rfl)
  have extras_count : (extras F).body.length = F.pos.length :=
    Open.count_each (fun S => Open.fresh I (singleB S)) F.pos (fun _ => rfl)
  have fixed_count : (anchor F).body.length = (base F).body.length :=
    Open.count_fixed (base F)
  rw [right,Open.count_close,Open.count_join,Open.count_join,arms_count,extras_count,
    Open.count_power,fixed_count,left,Open.count_close,Open.count_power,Open.count_fresh]

namespace Marked

omit [Fintype I] in
theorem count_tagged (q : CQ (Raw.ar (I:=I))) : (tagged q).body.length = q.body.length :=
  List.length_map _

theorem count_left :
    (left F).body.length = 4 + (F.neg.length + 1) * (F.pos.length + 1) := by
  rw [left,Open.count_close,Open.count_join,count_tagged,Raw.count_left]
  rfl

theorem count_right :
    (right F).body.length =
      (left F).body.length + (F.neg.length + 1) + F.neg.length + F.pos.length := by
  rw [right,Open.count_close,Open.count_join,count_tagged,Raw.count_right,
    Open.count_join,Open.count_power,Raw.count_left,count_left]
  change (4 + (F.neg.length + 1) * 1) + _ = _
  omega

end Marked
#print axioms count_left
#print axioms count_right
#print axioms Marked.count_left
#print axioms Marked.count_right
end
end Bag.Raw
