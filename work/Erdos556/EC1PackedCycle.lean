import EC1PackedSlots

/-!
An explicit cycle from a core path and disjoint neighbor pairs on both sides.
New proof developed by @fqlx for the EC1 part of Erdős 556.
-/

open SimpleGraph Finset

namespace EC1PathUnits

set_option backward.isDefEq.respectTransparency false in
/-- The supplied-pair version of bilateral packing.  The first `2*t+1` entries
of `p` form one path.  Each exceptional vertex is supplied two consecutive,
distinct core entries; all remaining core entries become singleton units. -/
theorem cycle_of_bilateral_packed_slots {V : Type*} (G : SimpleGraph V)
    {b t k l : ℕ} (hb : 2≤b) (hk : k≤b) (hl : l+1≤b)
    (p : Fin (b+l+2*t) ↪ V) (q : Fin (b+k) ↪ V)
    (x : Fin k ↪ V) (y : Fin l ↪ V)
    (hpq : ∀ i j, p i≠q j) (hpx : ∀ i j, p i≠x j)
    (hpy : ∀ i j, p i≠y j) (hqx : ∀ i j, q i≠x j)
    (hqy : ∀ i j, q i≠y j) (hxy : ∀ i j, x i≠y j)
    (hcross : ∀ i j, G.Adj (p i) (q j))
    (hpath : ∀ i j, j.val=i.val+1 → j.val≤2*t → G.Adj (p i) (p j))
    (hxpair : ∀ (j : Fin k) (i : Fin (b+k)),
      (i.val=2*j.val ∨ i.val=2*j.val+1) → G.Adj (x j) (q i))
    (hypair : ∀ (j : Fin l) (i : Fin (b+l+2*t)),
      (i.val=2*t+2*j.val+1 ∨ i.val=2*t+2*j.val+2) → G.Adj (y j) (p i)) :
    cycleGraph (2*(b+k+l+t)) ⊑ G := by
  classical
  let X (i : Fin b) (j : Fin (leftUnitLength t l i+1)) : V :=
    Sum.elim p y (leftUnitIndex t l hl ⟨i,j⟩)
  let Y (i : Fin b) (j : Fin (rightUnitLength k i+1)) : V :=
    Sum.elim q x (rightUnitIndex k hk ⟨i,j⟩)
  have hX : Function.Injective (fun a : (i : Fin b) × Fin (leftUnitLength t l i+1) => X a.1 a.2) :=
    (p.injective.sumElim y.injective hpy).comp (leftUnitIndex_injective t l hl)
  have hY : Function.Injective (fun a : (i : Fin b) × Fin (rightUnitLength k i+1) => Y a.1 a.2) :=
    (q.injective.sumElim x.injective hqx).comp (rightUnitIndex_injective k hk)
  have hXY (i j : Fin b) (a : Fin (leftUnitLength t l i+1))
      (c : Fin (rightUnitLength k j+1)) : X i a≠Y j c := by
    dsimp only [X,Y]
    cases leftUnitIndex t l hl ⟨i,a⟩ with
    | inl u =>
      cases rightUnitIndex k hk ⟨j,c⟩ with
      | inl z => exact hpq u z
      | inr z => exact hpx u z
    | inr u =>
      cases rightUnitIndex k hk ⟨j,c⟩ with
      | inl z => exact (hqy z u).symm
      | inr z => exact (hxy z u).symm
  have hXe (i : Fin b) (j : Fin (leftUnitLength t l i)) :
      G.Adj (X i j.castSucc) (X i j.succ) := by
    have hj := j.isLt
    by_cases hi : i.val=0
    · simp only [X,leftUnitIndex,hi,dif_pos,Sum.elim_inl]
      apply hpath
      · simp
      · have hlen : leftUnitLength t l i=2*t := by simp [leftUnitLength,hi]
        change j.val+1≤2*t
        omega
    · by_cases hi' : i.val≤l
      · have hj' : j.val=0 ∨ j.val=1 := by
          have hlen : leftUnitLength t l i=2 := by simp [leftUnitLength,hi,hi']
          omega
        rcases hj' with hj'|hj'
        · simp only [X,leftUnitIndex,hi,hi',dif_neg,dif_pos,Fin.val_castSucc,
            Fin.val_succ,hj',Nat.zero_add,zero_div,zero_add,show (0:ℕ)≠1 by omega,
            add_zero,Sum.elim_inl,Sum.elim_inr]
          apply (hypair _ _ ?_).symm
          left
          change 2*t+2*i.val-1+0/2=2*t+2*(i.val-1)+1
          omega
        · simp only [X,leftUnitIndex,hi,hi',dif_neg,dif_pos,Fin.val_castSucc,
            Fin.val_succ,hj',show (2:ℕ)≠1 by omega,show (1:ℕ)+1=2 by omega,
            Nat.div_self,Sum.elim_inl,Sum.elim_inr]
          apply hypair
          right
          change 2*t+2*i.val-1+2/2=2*t+2*(i.val-1)+2
          omega
      · have hlen : leftUnitLength t l i=0 := by simp [leftUnitLength,hi,hi']
        omega
  have hYe (i : Fin b) (j : Fin (rightUnitLength k i)) :
      G.Adj (Y i j.castSucc) (Y i j.succ) := by
    have hj := j.isLt
    by_cases hi : i.val<k
    · have hj' : j.val=0 ∨ j.val=1 := by
        have hlen : rightUnitLength k i=2 := by simp [rightUnitLength,hi]
        omega
      rcases hj' with hj'|hj'
      · simp only [Y,rightUnitIndex,hi,dif_pos,Fin.val_castSucc,Fin.val_succ,hj',
          show (0:ℕ)≠1 by omega,zero_add,add_zero,zero_div,dif_neg,
          Sum.elim_inl,Sum.elim_inr]
        apply (hxpair _ _ ?_).symm
        exact Or.inl rfl
      · simp only [Y,rightUnitIndex,hi,dif_pos,Fin.val_castSucc,Fin.val_succ,hj',
          show (2:ℕ)≠1 by omega,show (1:ℕ)+1=2 by omega,Nat.div_self,dif_neg,
          Sum.elim_inl,Sum.elim_inr]
        apply hxpair
        exact Or.inr rfl
    · have hlen : rightUnitLength k i=0 := by simp [rightUnitLength,hi]
      omega
  have Xend (i : Fin b) (j : Fin (leftUnitLength t l i+1))
      (hj : j.val=0 ∨ j.val=leftUnitLength t l i) : ∃ a, X i j=p a := by
    dsimp only [X,leftUnitIndex]
    split
    · exact ⟨_,rfl⟩
    · rename_i hi
      split
      · rename_i hi'
        split
        · rename_i hj'
          have hlen : leftUnitLength t l i=2 := by simp [leftUnitLength,hi,hi']
          omega
        · exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩
  have Yend (i : Fin b) (j : Fin (rightUnitLength k i+1))
      (hj : j.val=0 ∨ j.val=rightUnitLength k i) : ∃ a, Y i j=q a := by
    dsimp only [Y,rightUnitIndex]
    split
    · rename_i hi
      split
      · rename_i hj'
        have hlen : rightUnitLength k i=2 := by simp [rightUnitLength,hi]
        omega
      · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  have hjXY (i : Fin b) :
      G.Adj (X i (Fin.last (leftUnitLength t l i))) (Y i 0) := by
    obtain ⟨a,ha⟩ := Xend i (Fin.last _) (Or.inr rfl)
    obtain ⟨c,hc⟩ := Yend i 0 (Or.inl rfl)
    rw [ha,hc]
    exact hcross a c
  have hjYX (i : Fin b) :
      G.Adj (Y i (Fin.last (rightUnitLength k i))) (X (finRotate b i) 0) := by
    obtain ⟨a,ha⟩ := Yend i (Fin.last _) (Or.inr rfl)
    obtain ⟨c,hc⟩ := Xend (finRotate b i) 0 (Or.inl rfl)
    rw [ha,hc]
    exact (hcross c a).symm
  have htotal : (∑ i : Fin b, (leftUnitLength t l i+1))+
      (∑ i : Fin b, (rightUnitLength k i+1))=2*(b+k+l+t) := by
    rw [sum_leftUnitLength t l hl,sum_rightUnitLength k hk]
    omega
  rw [←htotal]
  apply cycle_of_alternating_path_units G (leftUnitLength t l) (rightUnitLength k)
    X Y (by omega) hX hY hXY hXe hYe hjXY hjYX

end EC1PathUnits

#print axioms EC1PathUnits.cycle_of_bilateral_packed_slots
