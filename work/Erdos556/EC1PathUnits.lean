import MatchingSplice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Hall.Finite

/-!
# Disjoint path units for the EC1 part of Erdős 556

New proofs developed by @fqlx.  The cyclic finite-vertex construction generalizes
`MatchingSplice.cycle_of_slots`, replacing its short slots by arbitrary nonempty
paths.  This module uses only pinned Mathlib and separately checked local graph
lemmas; it does not assume an Erdős 556 reduction hypothesis.
-/

open SimpleGraph Finset

namespace EC1PathUnits

set_option backward.isDefEq.respectTransparency false in
/-- Concatenate a cyclic sequence of disjoint, nonempty path units.  Singleton
units are allowed.  The only edges needed between units join each last vertex
to the first vertex of the next unit. -/
theorem cycle_of_path_units {V : Type*} (G : SimpleGraph V)
    {r : ℕ} (L : Fin r → ℕ)
    (v : (i : Fin r) → Fin (L i + 1) → V)
    (hsize : 3 ≤ ∑ i, (L i + 1))
    (hinj : Function.Injective (fun a : (i : Fin r) × Fin (L i + 1) => v a.1 a.2))
    (hpath : ∀ i (j : Fin (L i)),
      G.Adj (v i j.castSucc) (v i j.succ))
    (hjoin : ∀ i,
      G.Adj (v i (Fin.last (L i))) (v (finRotate r i) 0)) :
    cycleGraph (∑ i, (L i + 1)) ⊑ G := by
  classical
  cases r with
  | zero => simp at hsize
  | succ r =>
    let N := ∑ i : Fin (r+1), (L i+1)
    let e : ((i : Fin (r+1)) × Fin (L i+1)) ≃ Fin N := finSigmaFinEquiv
    let f (a : Fin N) : V := v (e.symm a).1 (e.symm a).2
    have ev (i : Fin (r+1)) (j : Fin (L i+1)) :
        (e ⟨i,j⟩).val = (∑ k : Fin i.val, (L (Fin.castLE i.isLt.le k)+1)) + j.val := by
      exact finSigmaFinEquiv_apply (n := fun i => L i+1) ⟨i,j⟩
    have f_e (i : Fin (r+1)) (j : Fin (L i+1)) : f (e ⟨i,j⟩) = v i j := by
      exact congrArg (fun a : (i : Fin (r+1)) × Fin (L i+1) => v a.1 a.2)
        (e.symm_apply_apply ⟨i,j⟩)
    have rot (a : Fin N) : (finRotate N a).val = (a.val+1)%N := by
      rw [finRotate_apply]
      simp [Fin.val_add, Nat.mod_eq_of_lt (by dsimp [N]; omega : 1 < N)]
    have inner (i : Fin (r+1)) (j : Fin (L i)) :
        finRotate N (e ⟨i,j.castSucc⟩) = e ⟨i,j.succ⟩ := by
      apply Fin.ext
      rw [rot, ev, ev]
      have hlt := (e ⟨i,j.succ⟩).isLt
      rw [ev] at hlt
      simp only [Fin.val_castSucc, Fin.val_succ] at *
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have boundary (i : Fin (r+1)) :
        finRotate N (e ⟨i,Fin.last (L i)⟩) =
          e ⟨finRotate (r+1) i,0⟩ := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · apply Fin.ext
        rw [rot, ev, finRotate_last, ev]
        simp only [Fin.val_last, Fin.val_zero, Fin.sum_univ_zero, zero_add, add_zero]
        have hN : N = (∑ k : Fin r, (L k.castSucc+1)) + (L (Fin.last r)+1) := by
          exact Fin.sum_univ_castSucc _
        change ((∑ k : Fin r, (L k.castSucc+1)) + L (Fin.last r) + 1) % N = 0
        have hlast : (∑ k : Fin r, (L k.castSucc+1)) + L (Fin.last r) + 1 = N := by omega
        rw [hlast, Nat.mod_self]
      · have hrot : finRotate (r+1) j.castSucc = j.succ := by
          exact finRotate_of_lt j.isLt
        apply Fin.ext
        rw [rot, ev, hrot, ev]
        simp only [Fin.val_last, Fin.val_zero, add_zero]
        have hp : (∑ k : Fin j.succ.val,
            (L (Fin.castLE j.succ.isLt.le k)+1)) =
            (∑ k : Fin j.castSucc.val,
              (L (Fin.castLE j.castSucc.isLt.le k)+1)) + (L j.castSucc+1) := by
          change (∑ k : Fin (j.val+1), (L (Fin.castLE j.succ.isLt.le k)+1)) = _
          rw [Fin.sum_univ_castSucc]
          rfl
        rw [hp]
        have hlt := (e ⟨j.succ,0⟩).isLt
        rw [ev] at hlt
        simp only [Fin.val_zero, add_zero, hp] at hlt
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
    have next (a : Fin N) : G.Adj (f a) (f (finRotate N a)) := by
      obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective a
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [boundary, f_e, f_e]
        exact hjoin i
      · rw [inner, f_e, f_e]
        exact hpath i k
    have hf : Function.Injective f := hinj.comp e.symm.injective
    have step (a c : Fin N) (hstep : (c-a).val=1) : G.Adj (f a) (f c) := by
      have ha := a.isLt
      have hc := c.isLt
      rw [Fin.val_sub] at hstep
      have he : c=finRotate N a := by
        apply Fin.ext
        rw [rot]
        by_cases hle : a.val≤c.val
        · rw [show N-a.val+c.val=N+(c.val-a.val) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hstep
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hstep
          have hlast : a.val+1=N := by omega
          rw [hlast, Nat.mod_self]
          omega
      rw [he]
      exact next a
    refine ⟨⟨⟨f,?_⟩,hf⟩⟩
    intro a c hac
    rcases cycleGraph_adj'.mp hac with h|h
    · exact (step c a h).symm
    · exact step a c h

end EC1PathUnits

#print axioms EC1PathUnits.cycle_of_path_units
