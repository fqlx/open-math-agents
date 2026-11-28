import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
Numerical bookkeeping for the regularity/connected-matching argument.
The margin in the matching threshold pays for cluster rounding and for the
small core deletion. Credit: @fqlx.
-/

namespace StabilityNumerics

theorem matching_threshold_embeds
    (N t : ℕ) (θ : ℝ) (hθ : 0 < θ) (hθsmall : θ ≤ 1 / 100)
    (ht : 16 ≤ θ * t) (hN : 4 * (t : ℝ) ≤ θ * N) :
    let s := t / 4 + Nat.ceil (θ * t)
    let w := N / t
    1 ≤ s ∧ (N : ℝ) / 2 ≤ (1 - θ / 4) * (2 * (s : ℝ) * (w : ℝ)) := by
  dsimp only
  have htpos : 0 < t := by
    by_contra h
    have : t = 0 := by omega
    norm_num [this] at ht
  have htR : (0 : ℝ) < t := by exact_mod_cast htpos
  have hsceil : θ * t ≤ (Nat.ceil (θ * t) : ℝ) := Nat.le_ceil _
  have hspos : 1 ≤ t / 4 + Nat.ceil (θ * t) := by
    have : (1 : ℝ) ≤ Nat.ceil (θ * t) := by linarith
    have : 1 ≤ Nat.ceil (θ * t) := by exact_mod_cast this
    omega
  refine ⟨hspos,?_⟩
  have hdiv4 : (t : ℝ) ≤ 4 * ((t / 4 : ℕ) : ℝ) + 3 := by
    have he := Nat.div_add_mod t 4
    have hm := Nat.mod_lt t (by omega : 0 < 4)
    exact_mod_cast (show t ≤ 4 * (t / 4) + 3 by omega)
  have hs : (1 / 2 + θ) * (t : ℝ) ≤
      2 * ((t / 4 + Nat.ceil (θ * t) : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hw : (1 - θ / 4) * (N : ℝ) ≤
      ((N / t : ℕ) : ℝ) * t := by
    have he := Nat.div_add_mod N t
    rw [Nat.mul_comm] at he
    have hm := Nat.mod_lt N htpos
    have hround : (N : ℝ) ≤ ((N / t : ℕ) : ℝ) * t + t := by
      exact_mod_cast (show N ≤ (N / t) * t + t by omega)
    nlinarith
  have hδ : 0 ≤ 1 - θ / 4 := by linarith
  have hcoef : (1 / 2 : ℝ) ≤ (1 - θ / 4) ^ 2 * (1 / 2 + θ) := by
    have hsquare := mul_le_mul_of_nonneg_right hθsmall hθ.le
    nlinarith [sq_nonneg θ, mul_nonneg hθ.le (sq_nonneg θ)]
  have hA := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (N / t) : (0 : ℝ) ≤ _)
  have hB := mul_le_mul_of_nonneg_left hw (show (0 : ℝ) ≤ 1 / 2 + θ by linarith)
  have hAB : (1 / 2 + θ) * ((1 - θ / 4) * (N : ℝ)) ≤
      2 * ((t / 4 + Nat.ceil (θ * t) : ℕ) : ℝ) * ((N / t : ℕ) : ℝ) := by
    nlinarith [hA,hB]
  have hC := mul_le_mul_of_nonneg_left hAB hδ
  have hD := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg N : (0 : ℝ) ≤ _)
  nlinarith [hC,hD]

theorem rounded_core_parameters
    (t m : ℕ) (θ : ℝ) (hθ : 0 < θ) (hθsmall : θ ≤ 1 / 100)
    (ht : 16 ≤ θ * t) (hmle : 4 * m ≤ t)
    (hloss : (t : ℝ) ≤ 4 * m + θ * t) :
    let s := t / 4 + Nat.ceil (θ * t)
    let h := s - m
    s = m + h ∧ 1 ≤ h ∧ (t : ℝ) / 5 ≤ m ∧ (h : ℝ) ≤ 10 * θ * m := by
  dsimp only
  have hmdiv : m ≤ t / 4 := by omega
  have hsceil : θ * t ≤ (Nat.ceil (θ * t) : ℝ) := Nat.le_ceil _
  have hsceil' : (Nat.ceil (θ * t) : ℝ) < θ * t + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hhpos : 1 ≤ Nat.ceil (θ * t) := by
    exact_mod_cast (show (1 : ℝ) ≤ Nat.ceil (θ * t) by linarith)
  have hsge : m ≤ t / 4 + Nat.ceil (θ * t) := by omega
  have he : t / 4 + Nat.ceil (θ * t) =
      m + (t / 4 + Nat.ceil (θ * t) - m) := by omega
  have heR : ((t / 4 : ℕ) : ℝ) + Nat.ceil (θ * t) =
      (m : ℝ) + ((t / 4 + Nat.ceil (θ * t) - m : ℕ) : ℝ) := by
    exact_mod_cast he
  have hdiv : 4 * ((t / 4 : ℕ) : ℝ) ≤ t := by
    exact_mod_cast Nat.mul_div_le t 4
  have hmR : (t : ℝ) / 5 ≤ m := by
    have hmul := mul_le_mul_of_nonneg_right hθsmall (Nat.cast_nonneg t : (0 : ℝ) ≤ _)
    nlinarith
  have hhR : ((t / 4 + Nat.ceil (θ * t) - m : ℕ) : ℝ) ≤ 2 * θ * t := by
    nlinarith
  refine ⟨he,by omega,hmR,?_⟩
  have hbound := mul_le_mul_of_nonneg_left hmR hθ.le
  nlinarith

end StabilityNumerics

#print axioms StabilityNumerics.matching_threshold_embeds
#print axioms StabilityNumerics.rounded_core_parameters
