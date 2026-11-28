import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
Rounding the maximum-missing-degree parameter used by reduced completion.
The concrete constant 2000001 includes completion loss and the final trimming
to a multiple of four. Credit: @fqlx.
-/

namespace MatchingStability

theorem reduced_degree_rounding_loss
    (θ : ℝ) (t : ℕ) (hθ : 0 < θ)
    (hlarge : 8 * (2000001 + 3 : ℝ) ≤ θ * t) :
    (2000001 * (Nat.ceil (θ * t / (8 * 2000001)) : ℝ) + 3) ≤ θ * t := by
  have hx : 0 ≤ θ * t / (8 * 2000001) :=
    div_nonneg (mul_nonneg hθ.le (Nat.cast_nonneg t)) (by norm_num)
  have hceil := Nat.ceil_lt_add_one hx
  norm_num at hceil hlarge ⊢
  nlinarith

theorem reduced_degree_rounding_lower (θ : ℝ) (t : ℕ) :
    θ * t / (8 * 2000001) ≤ (Nat.ceil (θ * t / (8 * 2000001)) : ℝ) :=
  Nat.le_ceil _

theorem reduced_exception_count_le_square
    (θ ε : ℝ) (t b : ℕ) (hθ : 0 ≤ θ)
    (hε : 2 * ε ≤ (θ / (8 * 2000001)) ^ 2)
    (hb : (b : ℝ) ≤ 2 * ε * (t : ℝ) ^ 2) :
    b ≤ Nat.ceil (θ * t / (8 * 2000001)) *
      Nat.ceil (θ * t / (8 * 2000001)) := by
  let D := Nat.ceil (θ * t / (8 * 2000001))
  have hx : 0 ≤ θ * t / (8 * 2000001) := by positivity
  have hD : θ * t / (8 * 2000001) ≤ (D : ℝ) := Nat.le_ceil _
  have hsq : (θ * t / (8 * 2000001)) ^ 2 ≤ (D : ℝ) ^ 2 :=
    (sq_le_sq₀ hx (Nat.cast_nonneg D)).mpr hD
  have hmul := mul_le_mul_of_nonneg_right hε (sq_nonneg (t : ℝ))
  have heq : (θ / (8 * 2000001)) ^ 2 * (t : ℝ) ^ 2 =
      (θ * t / (8 * 2000001)) ^ 2 := by ring
  have hreal : (b : ℝ) ≤ (D : ℝ) * D := by
    calc
      (b : ℝ) ≤ 2 * ε * (t : ℝ) ^ 2 := hb
      _ ≤ (θ / (8 * 2000001)) ^ 2 * (t : ℝ) ^ 2 := hmul
      _ = (θ * t / (8 * 2000001)) ^ 2 := heq
      _ ≤ (D : ℝ) ^ 2 := hsq
      _ = (D : ℝ) * D := by ring
  have hNat : b ≤ D * D := by exact_mod_cast hreal
  simpa [D] using hNat

theorem reduced_degree_rounding
    (θ ε : ℝ) (t b : ℕ) (hθ : 0 < θ)
    (hlarge : 8 * (2000001 + 3 : ℝ) ≤ θ * t)
    (hε : 2 * ε ≤ (θ / (8 * 2000001)) ^ 2)
    (hb : (b : ℝ) ≤ 2 * ε * (t : ℝ) ^ 2) :
    let D := Nat.ceil (θ * t / (8 * 2000001))
    (2000001 * D + 3 : ℝ) ≤ θ * t ∧
      θ * t / (8 * 2000001) ≤ (D : ℝ) ∧ b ≤ D * D := by
  exact ⟨reduced_degree_rounding_loss θ t hθ hlarge,
    reduced_degree_rounding_lower θ t,
    reduced_exception_count_le_square θ ε t b hθ.le hε hb⟩

#print axioms reduced_degree_rounding_loss
#print axioms reduced_exception_count_le_square
#print axioms reduced_degree_rounding

end MatchingStability
