import FiniteRegimeArithmetic
import FiniteExtremalPatterns
import StabilityNumerics

/-!
One compatible choice of constants for the finite stability, regularity,
host-density and block-size transfers. Credit: @fqlx.
-/

namespace MatchingStability

structure TransferParameters (α μ δ θ d : ℝ) : Prop where
  alpha_pos : 0 < α
  alpha_small : α ≤ 1
  mu_pos : 0 < μ
  mu_small : μ ≤ α / 100000
  delta_pos : 0 < δ
  theta_pos : 0 < θ
  theta_small : θ ≤ 1 / 10000
  theta_mu : 1000000 * θ ≤ μ
  theta_alpha : 100000000 * θ ≤ α
  theta_delta : 100000000 * θ ≤ δ * μ ^ 2
  density_alpha : 1000 * θ ≤ α * μ ^ 2
  density_delta : 1000 * θ ≤ δ * μ ^ 2
  d_pos : 0 < d
  d_alpha : d ≤ α / 100
  d_delta : d ≤ δ / 100

theorem exists_transfer_parameters (α μ δ : ℝ)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hμ : 0 < μ)
    (hμsmall : μ ≤ α / 100000) (hδ : 0 < δ) :
    ∃ θ d : ℝ, TransferParameters α μ δ θ d := by
  let θ := min (1 / 1000000 : ℝ)
    (min (μ / 1000000) (min (α * μ ^ 2 / 100000000) (δ * μ ^ 2 / 100000000)))
  let d := min α δ / 100
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have ht₀ : θ ≤ 1 / 1000000 := min_le_left _ _
  have htμ : θ ≤ μ / 1000000 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have htα : θ ≤ α * μ ^ 2 / 100000000 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have htδ : θ ≤ δ * μ ^ 2 / 100000000 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hμ₁ : μ ≤ 1 := by linarith
  have hμsq : μ ^ 2 ≤ 1 := by nlinarith
  have hαprod := mul_le_mul_of_nonneg_left hμsq hα.le
  have hd : 0 < d := div_pos (lt_min hα hδ) (by norm_num)
  have hdα : d ≤ α / 100 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hdδ : d ≤ δ / 100 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  refine ⟨θ,d,hα,hα₁,hμ,hμsmall,hδ,hθ,?_,?_,?_,?_,?_,?_,hd,hdα,hdδ⟩ <;> nlinarith

namespace TransferParameters

variable {α μ δ θ d : ℝ} (p : TransferParameters α μ δ θ d)

include p

theorem mu_le_one : μ ≤ 1 := by
  have := p.mu_small
  have := p.alpha_small
  linarith

theorem d_le_third : d ≤ 1 / 3 := by
  have := p.d_alpha
  have := p.alpha_small
  linarith

theorem regime {m h : ℕ} (hh : 1 ≤ h) (hm : 1000 * h ≤ m)
    (hsmall : (h : ℝ) ≤ 10 * θ * m) :
    RegimeParameters m h (α / 100) μ (δ / 100) := by
  have hα := p.alpha_pos
  have hδ := p.delta_pos
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have htα := mul_le_mul_of_nonneg_right p.theta_alpha hm0
  have htμ := mul_le_mul_of_nonneg_right p.theta_mu hm0
  have htδ := mul_le_mul_of_nonneg_right p.theta_delta hm0
  have hθm := mul_nonneg p.theta_pos.le hm0
  refine ⟨hh,hm,by positivity,?_,p.mu_pos,?_,by positivity,?_,?_,?_⟩
  · have := p.alpha_small
    linarith
  · have := p.mu_small
    linarith
  · nlinarith
  · nlinarith
  · nlinarith

theorem balanced_minimum {K : Type*} (T : Fin 4 → Finset K) (m : ℕ)
    (hs : BalancedBlockSizes T m (α / 100)) :
    ∀ i, μ * m ≤ ((T i).card : ℝ) := by
  intro i
  have hsum : μ ≤ 1 - α / 100 := by
    have := p.mu_small
    have := p.alpha_small
    linarith
  exact (mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg m)).trans (hs i)

theorem strong_ec3_minimum {K : Type*} (T : Fin 4 → Finset K) (m : ℕ)
    (hs : StrongEC3BlockSizes T m μ) :
    ∀ i, μ * m ≤ ((T i).card : ℝ) := by
  have hsum : μ ≤ 1 - 7 / 10 * μ := by
    have := p.mu_small
    have := p.alpha_small
    linarith
  have hsmall := (mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg m)).trans hs.1
  have hD : μ * m ≤ ((T 3).card : ℝ) := by
    have hh := hs.2.1
    have hn := mul_nonneg p.mu_pos.le (Nat.cast_nonneg m : (0 : ℝ) ≤ _)
    linarith
  intro i
  fin_cases i
  · exact hsmall.trans (min_le_left _ _)
  · exact hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  · exact hD

end TransferParameters

end MatchingStability

#print axioms MatchingStability.exists_transfer_parameters
#print axioms MatchingStability.TransferParameters.regime
