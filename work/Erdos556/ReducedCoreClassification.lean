import MissingDegreeCleaning
import QuantitativeCompleteClassification
import StabilityNumerics

/-!
Quantitative stability for a nearly complete reduced multicoloring, including
the completion and the rounding to a multiple of four. Credit: @fqlx.
-/

open SimpleGraph Finset

namespace MatchingStability

theorem nearly_complete_core_classification
    (t d : ℕ) (θ : ℝ) (hθ : 0 < θ) (hθsmall : θ ≤ 1 / 10000)
    (ht : 16 ≤ θ * t) (hloss : (2000001 * d + 3 : ℝ) ≤ θ * t)
    (c : Fin 3 → SimpleGraph (Fin t)) [∀ k, DecidableRel (c k).Adj]
    (hno : ∀ k, ¬ HasCM (c k) (t / 4 + Nat.ceil (θ * t)))
    (hsum : ∑ u : Fin t,
      (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card ≤ d * d) :
    ∃ (m h : ℕ) (f : Fin (4 * m) ↪ Fin t)
      (C : Fin 3 → SimpleGraph (Fin (4 * m))),
      1 ≤ h ∧ 1000 * h ≤ m ∧ (t : ℝ) / 5 ≤ m ∧
      (t : ℝ) ≤ 4 * m + θ * t ∧ (h : ℝ) ≤ 10 * θ * m ∧
      (∀ k u v, (c k).Adj (f u) (f v) → (C k).Adj u v) ∧
      (∀ k, ¬ HasCM (C k) (m + h)) ∧
      (∀ u v, u ≠ v → ∃ k, (C k).Adj u v) ∧
      (Nonempty (QuantitativeFourBlockCore C m h) ∨
        Nonempty (QuantitativeCliqueCore C m h)) := by
  classical
  let s := t / 4 + Nat.ceil (θ * t)
  have hsceil : θ * t ≤ (Nat.ceil (θ * t) : ℝ) := Nat.le_ceil _
  have hsceilpos : 1 ≤ Nat.ceil (θ * t) := by
    exact_mod_cast (show (1 : ℝ) ≤ Nat.ceil (θ * t) by linarith)
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hsize : Fintype.card (Fin t) ≤ 4 * s := by
    simp only [Fintype.card_fin]
    dsimp [s]
    omega
  obtain ⟨q,f,D,hq,hqt,hcD,hD,hcomplete⟩ :=
    exists_complete_core c s d hs hsize hno hsum
  simp only [Fintype.card_fin] at hq hqt
  let m := q / 4
  let h := s - m
  have hmq : 4 * m ≤ q := Nat.mul_div_le q 4
  have hmt : 4 * m ≤ t := hmq.trans hqt
  have hqround : q ≤ 4 * m + 3 := by dsimp [m]; omega
  have htloss : (t : ℝ) ≤ 4 * m + θ * t := by
    have hnat : t ≤ 4 * m + 2000001 * d + 3 := by omega
    have hreal : (t : ℝ) ≤ 4 * m + 2000001 * d + 3 := by exact_mod_cast hnat
    linarith
  obtain ⟨he,hh,hmlower,hhupper⟩ := StabilityNumerics.rounded_core_parameters
    t m θ hθ (by linarith) ht hmt htloss
  change s = m + h at he
  change 1 ≤ h at hh
  change (h : ℝ) ≤ 10 * θ * m at hhupper
  have hm : 1000 * h ≤ m := by
    have hprod := mul_le_mul_of_nonneg_right hθsmall (Nat.cast_nonneg m : (0 : ℝ) ≤ _)
    have hre : 1000 * (h : ℝ) ≤ m := by nlinarith
    exact_mod_cast hre
  let g : Fin (4 * m) ↪ Fin q := ⟨Fin.castLE hmq, Fin.castLE_injective hmq⟩
  let C : Fin 3 → SimpleGraph (Fin (4 * m)) := fun k => (D k).comap g
  have hCno (k : Fin 3) : ¬ HasCM (C k) (m + h) := by
    intro hCM
    have hCM' : HasCM (D k) (m + h) := hCM.map ⟨g,fun he => he⟩ g.injective
    rw [← he] at hCM'
    exact hD k hCM'
  have hCcover : ∀ u v : Fin (4 * m), u ≠ v → ∃ k, (C k).Adj u v := by
    intro u v huv
    exact hcomplete (g u) (g v) (fun h => huv (g.injective h))
  have hclass := quantitative_complete_three_color_classification C m h hh hm
    (Fintype.card_fin _) hCcover hCno
  refine ⟨m,h,g.trans f,C,hh,hm,hmlower,htloss,hhupper,?_,hCno,hCcover,hclass⟩
  intro k u v huv
  exact hcD k (g u) (g v) huv

end MatchingStability

#print axioms MatchingStability.nearly_complete_core_classification
