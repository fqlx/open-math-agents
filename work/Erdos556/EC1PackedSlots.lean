import EC1BilateralPacking

/-!
Explicit disjoint path slots for bilateral exceptional vertices in EC1.
New proof developed by @fqlx.
-/

open SimpleGraph Finset

namespace EC1PathUnits

set_option backward.isDefEq.respectTransparency false

def leftUnitLength {b : ℕ} (t l : ℕ) (i : Fin b) : ℕ :=
  if i.val=0 then 2*t else if i.val≤l then 2 else 0

def rightUnitLength {b : ℕ} (k : ℕ) (i : Fin b) : ℕ :=
  if i.val<k then 2 else 0

def leftUnitIndex {b : ℕ} (t l : ℕ) (hl : l+1≤b)
    (a : (i : Fin b) × Fin (leftUnitLength t l i+1)) :
    Fin (b+l+2*t) ⊕ Fin l :=
  if hi : a.1.val=0 then .inl ⟨a.2.val,by
    have := a.2.isLt
    have he : leftUnitLength t l a.1=2*t := by simp [leftUnitLength,hi]
    omega⟩
  else if hi' : a.1.val≤l then
    if hj : a.2.val=1 then .inr ⟨a.1.val-1,by omega⟩
    else .inl ⟨2*t+2*a.1.val-1+a.2.val/2,by
      have := a.1.isLt
      have hj' := a.2.isLt
      have he : leftUnitLength t l a.1=2 := by simp [leftUnitLength,hi,hi']
      omega⟩
  else .inl ⟨2*t+l+a.1.val,by have := a.1.isLt; omega⟩

def rightUnitIndex {b : ℕ} (k : ℕ) (hk : k≤b)
    (a : (i : Fin b) × Fin (rightUnitLength k i+1)) :
    Fin (b+k) ⊕ Fin k :=
  if hi : a.1.val<k then
    if hj : a.2.val=1 then .inr ⟨a.1.val,hi⟩
    else .inl ⟨2*a.1.val+a.2.val/2,by
      have hj' := a.2.isLt
      have he : rightUnitLength k a.1=2 := by simp [rightUnitLength,hi]
      omega⟩
  else .inl ⟨a.1.val+k,by have := a.1.isLt; omega⟩

theorem leftUnitIndex_injective {b : ℕ} (t l : ℕ) (hl : l+1≤b) :
    Function.Injective (leftUnitIndex t l hl) := by
  rintro ⟨i,a⟩ ⟨j,c⟩ he
  have ha := a.isLt
  have hc := c.isLt
  have hvals : i.val=j.val ∧ a.val=c.val := by
    dsimp only [leftUnitIndex] at he
    have ha' : a.val ≤ (if i.val=0 then 2*t else if i.val≤l then 2 else 0) := by exact Nat.le_of_lt_succ ha
    have hc' : c.val ≤ (if j.val=0 then 2*t else if j.val≤l then 2 else 0) := by exact Nat.le_of_lt_succ hc
    split at he <;> split at he <;>
      (try split at he) <;> (try split at he) <;> (try split at he) <;> (try split at he) <;>
      simp_all [leftUnitLength] <;> omega
  have hij : i=j := Fin.ext hvals.1
  cases hij
  congr 1
  exact Fin.ext hvals.2

theorem rightUnitIndex_injective {b : ℕ} (k : ℕ) (hk : k≤b) :
    Function.Injective (rightUnitIndex k hk) := by
  rintro ⟨i,a⟩ ⟨j,c⟩ he
  have ha := a.isLt
  have hc := c.isLt
  have hvals : i.val=j.val ∧ a.val=c.val := by
    dsimp only [rightUnitIndex] at he
    have ha' : a.val ≤ (if i.val<k then 2 else 0) := by exact Nat.le_of_lt_succ ha
    have hc' : c.val ≤ (if j.val<k then 2 else 0) := by exact Nat.le_of_lt_succ hc
    split at he <;> split at he <;>
      (try split at he) <;> (try split at he) <;>
      simp_all [rightUnitLength] <;> omega
  have hij : i=j := Fin.ext hvals.1
  cases hij
  congr 1
  exact Fin.ext hvals.2

theorem sum_leftUnitLength {b : ℕ} (t l : ℕ) (hl : l+1≤b) :
    (∑ i : Fin b, (leftUnitLength t l i+1))=b+2*t+2*l := by
  classical
  haveI : NeZero b := ⟨by omega⟩
  have hform (i : Fin b) : leftUnitLength t l i =
      (if i.val=0 then 2*t else 0)+(if i.val≠0 ∧ i.val≤l then 2 else 0) := by
    dsimp only [leftUnitLength]
    split <;> split <;> simp_all <;> omega
  have hzero : (univ.filter (fun i : Fin b => i.val=0)).card=1 := by
    have hs : univ.filter (fun i : Fin b => i.val=0)={0} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      simpa only [Fin.val_zero] using (Fin.val_eq_val i 0)
    rw [hs,card_singleton]
  have hpos : (univ.filter (fun i : Fin b => i.val≠0 ∧ i.val≤l)).card=l := by
    have hs : univ.filter (fun i : Fin b => i.val≠0 ∧ i.val≤l)=
        Ioc (0 : Fin b) ⟨l,by omega⟩ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_Ioc, Fin.lt_def, Fin.le_def, Fin.val_zero]
      omega
    rw [hs,Fin.card_Ioc]
    simp
  simp_rw [hform]
  rw [sum_add_distrib, sum_add_distrib, sum_ite, sum_ite]
  simp only [sum_const, sum_const_zero, add_zero, nsmul_eq_mul, hzero, hpos,
    card_univ, Fintype.card_fin, one_mul, mul_one]
  norm_num
  omega

theorem sum_rightUnitLength {b : ℕ} (k : ℕ) (hk : k≤b) :
    (∑ i : Fin b, (rightUnitLength k i+1))=b+2*k := by
  classical
  have hc : (univ.filter (fun i : Fin b => i.val<k)).card=k := by
    rw [Fin.card_filter_val_lt, Nat.min_eq_right hk]
  simp only [rightUnitLength, sum_add_distrib, sum_ite, sum_const, sum_const_zero,
    add_zero, nsmul_eq_mul, hc, card_univ, Fintype.card_fin, mul_one]
  norm_num
  omega

end EC1PathUnits

#print axioms EC1PathUnits.leftUnitIndex_injective
#print axioms EC1PathUnits.rightUnitIndex_injective
