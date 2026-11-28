import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-!
Disjoint ordered neighbor pairs for exceptional vertices in the EC1 argument.
New proof developed by @fqlx, using Mathlib's proved finite Hall theorem.
-/

open Finset

namespace EC1PathUnits

/-- If the `i`th candidate set has at least `2*(i+1)` elements, one can choose
two elements from each set, with all chosen elements distinct.  No nesting of
the candidate sets is required. -/
theorem choose_ordered_neighbor_pairs {V : Type*} [DecidableEq V]
    {k : ℕ} (A : Fin k → Finset V)
    (hA : ∀ i, 2*(i.val+1) ≤ (A i).card) :
    ∃ p : Fin (2*k) ↪ V, ∀ j,
      p j ∈ A ⟨j.val/2,by have := j.isLt; omega⟩ := by
  classical
  let idx (j : Fin (2*k)) : Fin k := ⟨j.val/2,by have := j.isLt; omega⟩
  let B (j : Fin (2*k)) : Finset V := A (idx j)
  have hall : ∀ s : Finset (Fin (2*k)), s.card ≤ (s.biUnion B).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    let j := s.max' hs
    have hj : j ∈ s := s.max'_mem hs
    have hsub : s ⊆ Iic j := by
      intro z hz
      exact mem_Iic.mpr (s.le_max' z hz)
    have hcard : s.card ≤ j.val+1 := by
      simpa only [Fin.card_Iic] using card_le_card hsub
    have hjcard := hA (idx j)
    have hunion : (A (idx j)).card ≤ (s.biUnion B).card := by
      apply card_le_card
      intro x hx
      exact mem_biUnion.mpr ⟨j,hj,hx⟩
    have hsmall : s.card ≤ 2*((idx j).val+1) := by
      dsimp only [idx]
      omega
    exact hsmall.trans (hjcard.trans hunion)
  obtain ⟨p,hp,hpA⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' B).mp hall
  exact ⟨⟨p,hp⟩,hpA⟩

end EC1PathUnits

#print axioms EC1PathUnits.choose_ordered_neighbor_pairs
