import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Explicit quantitative margins for the three extremal regimes.
Credit: @fqlx. -/

namespace MatchingStability

structure RegimeParameters (m h : ℕ) (α μ δ : ℝ) : Prop where
  positiveH : 1 ≤ h
  largeM : 1000 * h ≤ m
  alpha_pos : 0 < α
  alpha_small : α ≤ 1 / 100
  mu_pos : 0 < μ
  mu_small : μ ≤ α / 1000
  delta_pos : 0 < δ
  hAlpha : (h : ℝ) ≤ α * m / 100000
  hMu : (h : ℝ) ≤ μ * m / 10000
  hDelta : (h : ℝ) ≤ δ * μ ^ 2 * m / 100000

namespace RegimeParameters

variable {m h : ℕ} {α μ δ : ℝ}

theorem m_pos (p : RegimeParameters m h α μ δ) : 0 < m := by
  have := p.positiveH
  have := p.largeM
  omega

theorem mu_le_half (p : RegimeParameters m h α μ δ) : μ ≤ 1 / 2 := by
  have := p.mu_small
  have := p.alpha_small
  linarith

theorem tau_gap (p : RegimeParameters m h α μ δ) :
    10 * μ * m ≤ α / 100 * m := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hh := mul_le_mul_of_nonneg_right p.mu_small hm
  nlinarith

theorem cast_lower (p : RegimeParameters m h α μ δ) (x : ℕ)
    (hx : m - 9 * h + 1 ≤ x) :
    (m : ℝ) - 9 * h + 1 ≤ x := by
  have hm := p.largeM
  have hn : m + 1 ≤ x + 9 * h := by omega
  have hr : (m : ℝ) + 1 ≤ (x : ℝ) + 9 * h := by exact_mod_cast hn
  linarith

theorem cast_upper (p : RegimeParameters m h α μ δ) (x : ℕ)
    (hx : x ≤ m + h - 1) :
    (x : ℝ) ≤ m + h - 1 := by
  have hm := p.m_pos
  have hn : x + 1 ≤ m + h := by omega
  have hr : (x : ℝ) + 1 ≤ (m : ℝ) + h := by exact_mod_cast hn
  linarith

theorem balanced_lower_of_near_m (p : RegimeParameters m h α μ δ) (x : ℝ)
    (hx : (m : ℝ) - 9 * h ≤ x) :
    (1 - α) * m ≤ x ∧ (m : ℝ) / 2 ≤ x := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hαm := mul_nonneg p.alpha_pos.le hm
  have hαupper := mul_le_mul_of_nonneg_right p.alpha_small hm
  have hh := p.hAlpha
  constructor <;> nlinarith

theorem ec1_budget (p : RegimeParameters m h α μ δ) :
    128 * (h : ℝ) * m ≤ α * ((m : ℝ) / 2) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hh := mul_le_mul_of_nonneg_right p.hAlpha hm
  have hn := mul_nonneg p.alpha_pos.le (sq_nonneg (m : ℝ))
  nlinarith

theorem ec2_budget (p : RegimeParameters m h α μ δ) (e : ℝ)
    (he : e ≤ α / 100 * m + 80 * h) :
    8 * e * m ≤ α * ((m : ℝ) / 2) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hh := mul_le_mul_of_nonneg_right p.hAlpha hm
  have he' := mul_le_mul_of_nonneg_right he hm
  have hn := mul_nonneg p.alpha_pos.le (sq_nonneg (m : ℝ))
  nlinarith

theorem ec3_budget (p : RegimeParameters m h α μ δ) :
    128 * (h : ℝ) * m ≤ δ * (μ * m) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hh := mul_le_mul_of_nonneg_right p.hDelta hm
  have hn := mul_nonneg p.delta_pos.le (sq_nonneg (μ * (m : ℝ)))
  nlinarith

theorem strong_ec3_numeric (p : RegimeParameters m h α μ δ)
    (a b c d : ℝ)
    (had : a + d = 2 * m + 8 * h)
    (hbl : (m : ℝ) - 9 * h + 1 ≤ b) (hcl : (m : ℝ) - 9 * h + 1 ≤ c)
    (hbu : b ≤ m + h - 1) (hcu : c ≤ m + h - 1)
    (hdl : α / 100 * m ≤ d) (hdu : d ≤ (1 - α / 100) * m) :
    (1 - 7 / 10 * μ) * m ≤ min a (min b c) ∧
      2 * μ * m ≤ d ∧ max b (max c d) + 2 * μ * m ≤ a ∧
      a + d ≤ (1 + 1 / 5 * μ) * (2 * m) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hμm := mul_nonneg p.mu_pos.le hm
  have hαm := mul_nonneg p.alpha_pos.le hm
  have hgap := p.tau_gap
  have hsmall := p.hMu
  have hA : (1 - 7 / 10 * μ) * m ≤ a := by nlinarith
  have hB : (1 - 7 / 10 * μ) * m ≤ b := by nlinarith
  have hC : (1 - 7 / 10 * μ) * m ≤ c := by nlinarith
  have hb : b ≤ a - 2 * μ * m := by nlinarith
  have hc : c ≤ a - 2 * μ * m := by nlinarith
  have hd : d ≤ a - 2 * μ * m := by nlinarith
  refine ⟨le_min hA (le_min hB hC),?_,?_,?_⟩
  · nlinarith
  · have hmax := max_le hb (max_le hc hd)
    linarith
  · nlinarith

end RegimeParameters

#print axioms RegimeParameters.ec1_budget
#print axioms RegimeParameters.ec2_budget
#print axioms RegimeParameters.ec3_budget
#print axioms RegimeParameters.strong_ec3_numeric

end MatchingStability
