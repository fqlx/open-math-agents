import CommonRegularity

/-!
Unweighted density-deficit accounting and its host-graph consequence.
The final lift uses @bmander's `lift_density` from PR #13771, audited in
CommonRegularity.lean with the original Mathlib author notices.
The exceptional-pair accounting is new: @fqlx.
-/

open Finset SimpleGraph
open scoped BigOperators

namespace CommonRegularity

theorem sum_deficit_of_exceptional_set
    {I : Type*} [DecidableEq I] (S bad : Finset I) (f : I → ℝ) (d : ℝ)
    (hbad : bad ⊆ S) (hd : 0 ≤ d)
    (hf : ∀ i ∈ S, 0 ≤ f i)
    (hgood : ∀ i ∈ S, i ∉ bad → 1-2*d ≤ f i) :
    ∑ i ∈ S, (1-f i) ≤ 2*d*S.card+bad.card := by
  have hgoodSum : ∑ i ∈ S\bad, (1-f i) ≤ 2*d*((S\bad).card : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ S\bad, (2*d) := sum_le_sum (by
        intro i hi
        have h := hgood i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
        linarith)
      _ = _ := by simp [mul_comm]
  have hbadSum : ∑ i ∈ bad, (1-f i) ≤ (bad.card : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ bad, (1 : ℝ) := sum_le_sum (by
        intro i hi
        have h := hf i (hbad hi)
        linarith)
      _ = _ := by simp
  rw [← sum_sdiff hbad]
  calc
    _ ≤ 2*d*((S\bad).card : ℝ)+bad.card := add_le_add hgoodSum hbadSum
    _ ≤ 2*d*S.card+bad.card := by
      gcongr
      exact sdiff_subset

/-- The error is at most `2d` on every good pair and at most one on every
exceptional pair. Both pairs and errors are counted with their orientation. -/
theorem sum_deficit_of_bad_pairs
    {I J : Type*} [DecidableEq I] [DecidableEq J]
    (A : Finset I) (B : Finset J) (bad : Finset (I×J))
    (f : I → J → ℝ) (d : ℝ) (hbad : bad ⊆ A×ˢB) (hd : 0 ≤ d)
    (hf : ∀ i ∈ A, ∀ j ∈ B, 0 ≤ f i j)
    (hgood : ∀ i ∈ A, ∀ j ∈ B, (i,j) ∉ bad → 1-2*d ≤ f i j) :
    ∑ ij ∈ A×ˢB, (1-f ij.1 ij.2) ≤ 2*d*A.card*B.card+bad.card := by
  have h := sum_deficit_of_exceptional_set (A×ˢB) bad (fun ij => f ij.1 ij.2) d
    hbad hd
    (fun ij hij => hf ij.1 (mem_product.mp hij).1 ij.2 (mem_product.mp hij).2)
    (fun ij hij => hgood ij.1 (mem_product.mp hij).1 ij.2 (mem_product.mp hij).2)
  simpa only [card_product,Nat.cast_mul,mul_assoc] using h

theorem lift_density_of_bad_pairs
    {V : Type*} [DecidableEq V] {T : Finset V} (P : Finpartition T)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset (Finset V)) (bad : Finset (Finset V×Finset V))
    (hA : A ⊆ P.parts) (hB : B ⊆ P.parts)
    (w : ℕ) (hw : ∀ X ∈ P.parts, w ≤ X.card ∧ X.card ≤ 2*w)
    (d α : ℝ) (hd : 0 ≤ d) (hα : 0 ≤ α)
    (hbad : bad ⊆ A×ˢB)
    (hgood : ∀ X ∈ A, ∀ Y ∈ B, (X,Y) ∉ bad →
      1-2*d ≤ (G.edgeDensity X Y : ℝ))
    (hbudget : 2*d*A.card*B.card+bad.card ≤ α/4*A.card*B.card) :
    (1-α)*((A.sup id).card : ℝ)*(B.sup id).card ≤
      ∑ x ∈ A.sup id, (((B.sup id).filter (G.Adj x)).card : ℝ) := by
  apply lift_density P G hA hB hw hα
  apply le_trans (sum_deficit_of_bad_pairs A B bad
    (fun X Y => (G.edgeDensity X Y : ℝ)) d hbad hd ?_ hgood) hbudget
  intro X _ Y _
  exact_mod_cast G.edgeDensity_nonneg X Y

/-- A bad-pair proportion `β` and a good-pair density loss `2d` give host
density loss at most `8d+4β`, accounting for unequal cluster sizes. -/
theorem lift_density_of_bad_pair_fraction
    {V : Type*} [DecidableEq V] {T : Finset V} (P : Finpartition T)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset (Finset V)) (bad : Finset (Finset V×Finset V))
    (hA : A ⊆ P.parts) (hB : B ⊆ P.parts)
    (w : ℕ) (hw : ∀ X ∈ P.parts, w ≤ X.card ∧ X.card ≤ 2*w)
    (d β : ℝ) (hd : 0 ≤ d) (hβ : 0 ≤ β)
    (hbad : bad ⊆ A×ˢB)
    (hbadSize : (bad.card : ℝ) ≤ β*A.card*B.card)
    (hgood : ∀ X ∈ A, ∀ Y ∈ B, (X,Y) ∉ bad →
      1-2*d ≤ (G.edgeDensity X Y : ℝ)) :
    (1-(8*d+4*β))*((A.sup id).card : ℝ)*(B.sup id).card ≤
      ∑ x ∈ A.sup id, (((B.sup id).filter (G.Adj x)).card : ℝ) := by
  apply lift_density_of_bad_pairs P G A B bad hA hB w hw d (8*d+4*β) hd
    (by positivity) hbad hgood
  calc
    _ ≤ 2*d*A.card*B.card+β*A.card*B.card := add_le_add le_rfl hbadSize
    _ = (8*d+4*β)/4*A.card*B.card := by ring

end CommonRegularity

#print axioms CommonRegularity.sum_deficit_of_bad_pairs
#print axioms CommonRegularity.lift_density_of_bad_pairs
#print axioms CommonRegularity.lift_density_of_bad_pair_fraction
