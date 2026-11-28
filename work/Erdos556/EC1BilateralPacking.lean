import EC1PathUnits
import EC1NeighborPairs
import FourBlockPathSupport

/-!
# Bilateral exceptional-vertex packing

New proofs developed by @fqlx for the EC1 part of Erdős 556.
The construction alternates disjoint paths whose endpoints lie in the two
complete-join cores.  Ordered neighbor pairs are supplied by the separately
checked Hall lemma in `EC1NeighborPairs`.
-/

open SimpleGraph Finset

namespace EC1PathUnits

set_option backward.isDefEq.respectTransparency false in
/-- Alternate two equally numerous families of disjoint path units. -/
theorem cycle_of_alternating_path_units {V : Type*} (G : SimpleGraph V)
    {b : ℕ} (L R : Fin b → ℕ)
    (x : (i : Fin b) → Fin (L i+1) → V)
    (y : (i : Fin b) → Fin (R i+1) → V)
    (hsize : 3 ≤ (∑ i, (L i+1)) + ∑ i, (R i+1))
    (hx : Function.Injective (fun a : (i : Fin b) × Fin (L i+1) => x a.1 a.2))
    (hy : Function.Injective (fun a : (i : Fin b) × Fin (R i+1) => y a.1 a.2))
    (hdisj : ∀ i j a c, x i a ≠ y j c)
    (hxedge : ∀ i (j : Fin (L i)), G.Adj (x i j.castSucc) (x i j.succ))
    (hyedge : ∀ i (j : Fin (R i)), G.Adj (y i j.castSucc) (y i j.succ))
    (hxy : ∀ i, G.Adj (x i (Fin.last (L i))) (y i 0))
    (hyx : ∀ i, G.Adj (y i (Fin.last (R i))) (x (finRotate b i) 0)) :
    cycleGraph ((∑ i, (L i+1)) + ∑ i, (R i+1)) ⊑ G := by
  classical
  let K (i : Fin b) := L i+R i+1
  let v (i : Fin b) (j : Fin (K i+1)) : V :=
    if h : j.val<L i+1 then x i ⟨j.val,h⟩
    else y i ⟨j.val-(L i+1),by have := j.isLt; dsimp [K] at *; omega⟩
  have vx (i : Fin b) (j : Fin (K i+1)) (h : j.val<L i+1) :
      v i j=x i ⟨j.val,h⟩ := dif_pos h
  have vy (i : Fin b) (j : Fin (K i+1)) (h : L i+1≤j.val) :
      v i j=y i ⟨j.val-(L i+1),by have := j.isLt; dsimp [K] at *; omega⟩ :=
    dif_neg (by omega)
  have hv : Function.Injective (fun a : (i : Fin b) × Fin (K i+1) => v a.1 a.2) := by
    rintro ⟨i,a⟩ ⟨j,c⟩ hac
    change v i a = v j c at hac
    by_cases ha : a.val<L i+1 <;> by_cases hc : c.val<L j+1
    · rw [vx i a ha, vx j c hc] at hac
      have he := @hx ⟨i,⟨a.val,ha⟩⟩ ⟨j,⟨c.val,hc⟩⟩ hac
      have hi := congrArg Sigma.fst he
      have hj := congrArg (fun z : (i : Fin b) × Fin (L i+1) => z.2.val) he
      cases hi
      congr 1
      exact Fin.ext hj
    · rw [vx i a ha, vy j c (by omega)] at hac
      exact (hdisj _ _ _ _ hac).elim
    · rw [vy i a (by omega), vx j c hc] at hac
      exact (hdisj _ _ _ _ hac.symm).elim
    · rw [vy i a (by omega), vy j c (by omega)] at hac
      have he := @hy
        ⟨i,⟨a.val-(L i+1),by have := a.isLt; dsimp [K] at *; omega⟩⟩
        ⟨j,⟨c.val-(L j+1),by have := c.isLt; dsimp [K] at *; omega⟩⟩ hac
      have hi := congrArg Sigma.fst he
      have hj := congrArg (fun z : (i : Fin b) × Fin (R i+1) => z.2.val) he
      cases hi
      congr 1
      apply Fin.ext
      dsimp only at hj
      omega
  have hedge (i : Fin b) (j : Fin (K i)) :
      G.Adj (v i j.castSucc) (v i j.succ) := by
    have hj := j.isLt
    by_cases h : j.val<L i
    · rw [vx i j.castSucc (by simpa using Nat.lt_succ_of_lt h),
        vx i j.succ (by simpa using Nat.succ_lt_succ h)]
      exact hxedge i ⟨j.val,h⟩
    · by_cases he : j.val=L i
      · rw [vx i j.castSucc (by simp only [Fin.val_castSucc]; omega),
          vy i j.succ (by simp only [Fin.val_succ]; omega)]
        convert hxy i using 1 <;> congr 1 <;> apply Fin.ext <;> simp only [Fin.val_last, Fin.val_zero]
        · exact he
        · simp only [Fin.val_succ]
          omega
      · rw [vy i j.castSucc (by simp only [Fin.val_castSucc]; omega),
          vy i j.succ (by simp only [Fin.val_succ]; omega)]
        have hrem : j.val-(L i+1)<R i := by dsimp [K] at hj; omega
        convert hyedge i ⟨j.val-(L i+1),hrem⟩ using 1
        congr 1
        congr 1
        apply Fin.ext
        simp only [Fin.val_succ]
        omega
  have hjoin (i : Fin b) :
      G.Adj (v i (Fin.last (K i))) (v (finRotate b i) 0) := by
    rw [vy i (Fin.last (K i)) (by simp only [Fin.val_last]; dsimp [K]; omega),
      vx (finRotate b i) 0 (by simp)]
    convert hyx i using 1 <;> congr 1 <;> apply Fin.ext
    · simp only [Fin.val_last]
      dsimp [K]
      omega
  have hsum : (∑ i, (K i+1))=(∑ i, (L i+1))+∑ i, (R i+1) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [K]
    omega
  rw [←hsum]
  exact cycle_of_path_units G K v (by omega) hv hedge hjoin

end EC1PathUnits

#print axioms EC1PathUnits.cycle_of_alternating_path_units
