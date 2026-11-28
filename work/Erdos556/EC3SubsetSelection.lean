import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Finite subset selection for repaired EC3 absorption

Keep the complete block A and trim Q and D to obtain exactly 2m vertices.
Choose Q first, then preserve as many of the good D₀ vertices as possible.
The resulting exceptional D vertices still number at most 10d.
-/

open Finset

namespace EC3SubsetSelection

theorem exists_trimmed_blocks {V : Type*} [DecidableEq V]
    (m d : ℕ) (A Q D₀ D : Finset V)
    (hmd : 10 * d ≤ m) (hA : A.card < 2 * m)
    (hD₀D : D₀ ⊆ D)
    (htotal : 2 * m ≤ A.card + Q.card + D.card)
    (hleft : m + 10 * d ≤ A.card + Q.card)
    (hbad : D.card ≤ D₀.card + 10 * d) :
    ∃ Q' D₀' D' : Finset V,
      Q' ⊆ Q ∧ D₀' ⊆ D₀ ∧ D₀' ⊆ D' ∧ D' ⊆ D ∧
      A.card + Q'.card + D'.card = 2 * m ∧
      m + 10 * d ≤ A.card + Q'.card ∧
      D'.card ≤ D₀'.card + 10 * d := by
  obtain ⟨Q', hQ'Q, hQ'card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_left Q.card (2 * m - A.card))
  let r := 2 * m - A.card - Q'.card
  have hQ'bound : Q'.card ≤ 2 * m - A.card := by
    rw [hQ'card]
    exact Nat.min_le_right _ _
  have hrD : r ≤ D.card := by
    dsimp only [r]
    omega
  obtain ⟨D₀', hD₀'D₀, hD₀'card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_left D₀.card r)
  have hD₀'r : D₀'.card ≤ r := by
    rw [hD₀'card]
    exact Nat.min_le_right _ _
  obtain ⟨D', hD₀'D', hD'D, hD'card⟩ :=
    Finset.exists_subsuperset_card_eq (hD₀'D₀.trans hD₀D) hD₀'r hrD
  refine ⟨Q', D₀', D', hQ'Q, hD₀'D₀, hD₀'D', hD'D, ?_, ?_, ?_⟩
  · dsimp only [r] at hD'card
    omega
  · omega
  · have hsize := Finset.card_le_card hD'D
    omega

#print axioms exists_trimmed_blocks

end EC3SubsetSelection
