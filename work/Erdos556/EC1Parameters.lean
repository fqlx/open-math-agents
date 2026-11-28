import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open Finset

namespace EC1Parameters

noncomputable def alpha0 : ℝ := 1 / 1000000000000
def cleaningThreshold (m : ℕ) : ℕ := m / 100000
def errorBudget (m : ℕ) : ℕ := 12 * cleaningThreshold m + 24

theorem alpha0_pos : 0 < alpha0 := by norm_num [alpha0]

theorem fixed_constants (m : ℕ) (hm : 1000000000 ≤ m) :
    1 ≤ cleaningThreshold m ∧
    1000 * errorBudget m ≤ m ∧
    m ≤ 200000 * cleaningThreshold m ∧
    m / 2 + 2 * cleaningThreshold m + 2 + errorBudget m ≤ m ∧
    100 * (errorBudget m + 6) + 1000 ≤ m := by
  dsimp only [cleaningThreshold, errorBudget]
  omega

theorem alpha_mul_le_threshold (m : ℕ) (hm : 1000000000 ≤ m)
    (α : ℝ) (hα : α ≤ alpha0) :
    α * (m : ℝ) ≤ cleaningThreshold m := by
  have hmd : (m : ℝ) ≤ 200000 * (cleaningThreshold m : ℝ) := by
    exact_mod_cast (fixed_constants m hm).2.2.1
  calc
    α * (m : ℝ) ≤ alpha0 * m := mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg m)
    _ ≤ alpha0 * (200000 * (cleaningThreshold m : ℝ)) :=
      mul_le_mul_of_nonneg_left hmd alpha0_pos.le
    _ ≤ cleaningThreshold m := by
      dsimp only [alpha0]
      nlinarith [Nat.cast_nonneg (α := ℝ) (cleaningThreshold m)]

theorem block_upper {m : ℕ} {α : ℝ} (a : Fin 4 → ℕ)
    (hsum : ∑ i, a i = 4 * m)
    (hlower : ∀ i, (1 - α) * (m : ℝ) ≤ a i) :
    ∀ i, (a i : ℝ) ≤ (1 + 3 * α) * m := by
  have hsum' : a 0 + a 1 + a 2 + a 3 = 4 * m := by
    simpa [Fin.sum_univ_succ, add_assoc] using hsum
  have hsumR : (a 0 : ℝ) + a 1 + a 2 + a 3 = 4 * (m : ℝ) := by exact_mod_cast hsum'
  have h0 := hlower 0
  have h1 := hlower 1
  have h2 := hlower 2
  have h3 := hlower 3
  intro i
  fin_cases i
  · change (a 0 : ℝ) ≤ (1 + 3 * α) * m
    nlinarith
  · change (a 1 : ℝ) ≤ (1 + 3 * α) * m
    nlinarith
  · change (a 2 : ℝ) ≤ (1 + 3 * α) * m
    nlinarith
  · change (a 3 : ℝ) ≤ (1 + 3 * α) * m
    nlinarith

theorem block_upper_nat {m : ℕ} (hm : 1000000000 ≤ m)
    {α : ℝ} (hα : α ≤ alpha0) (a : Fin 4 → ℕ)
    (hsum : ∑ i, a i = 4 * m)
    (hlower : ∀ i, (1 - α) * (m : ℝ) ≤ a i) :
    ∀ i, a i ≤ m + 3 * cleaningThreshold m := by
  intro i
  have hu := block_upper a hsum hlower i
  have ht := alpha_mul_le_threshold m hm α hα
  have h : (a i : ℝ) ≤ m + 3 * (cleaningThreshold m : ℝ) := by nlinarith
  exact_mod_cast h

theorem density_budget {m w z : ℕ} (hm : 1000000000 ≤ m)
    (hw : w ≤ 2 * m) (hz : z ≤ 2 * m)
    {α : ℝ} (hα : α ≤ alpha0) :
    α * (w : ℝ) * z ≤ (cleaningThreshold m : ℝ) * cleaningThreshold m := by
  have hwR : (w : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hw
  have hzR : (z : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hz
  have hmd : (m : ℝ) ≤ 200000 * (cleaningThreshold m : ℝ) := by
    exact_mod_cast (fixed_constants m hm).2.2.1
  have hsquare : (m : ℝ) * m ≤
      (200000 * (cleaningThreshold m : ℝ)) * (200000 * cleaningThreshold m) :=
    mul_le_mul hmd hmd (Nat.cast_nonneg m) (by positivity)
  calc
    α * (w : ℝ) * z ≤ alpha0 * w * z :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg w)) (Nat.cast_nonneg z)
    _ ≤ alpha0 * (2 * (m : ℝ)) * (2 * m) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hwR alpha0_pos.le) hzR
        (Nat.cast_nonneg z) (mul_nonneg alpha0_pos.le (by positivity))
    _ ≤ (cleaningThreshold m : ℝ) * cleaningThreshold m := by
      dsimp only [alpha0]
      nlinarith only [hsquare, mul_self_nonneg (cleaningThreshold m : ℝ)]

theorem cleaned_core_size {m w k : ℕ} (hm : 1000000000 ≤ m)
    {α : ℝ} (hα : α ≤ alpha0)
    (hlower : (1 - α) * (m : ℝ) ≤ w)
    (hloss : w ≤ k + 3 * cleaningThreshold m + 24) :
    m ≤ k + errorBudget m := by
  have ht := alpha_mul_le_threshold m hm α hα
  have hL : (w : ℝ) ≤ k + 3 * (cleaningThreshold m : ℝ) + 24 := by exact_mod_cast hloss
  have h : (m : ℝ) ≤ k + 12 * (cleaningThreshold m : ℝ) + 24 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (cleaningThreshold m)]
  dsimp only [errorBudget]
  exact_mod_cast h

#print axioms fixed_constants
#print axioms density_budget
#print axioms cleaned_core_size

end EC1Parameters
