import HostBlockSizeTransfer

/-!
Small arithmetic interfaces for the host lifting error `w * loss + t`.
They separate fractional cluster loss from equitable-part rounding.
Credit: @fqlx.
-/

namespace MatchingStability

theorem cluster_error_budget
    (N t w loss : ℕ) (C θ : ℝ) (hθ : 0 ≤ θ)
    (hwt : w * t ≤ N)
    (hloss : C * loss ≤ θ * t) (hround : C * t ≤ θ * N) :
    C * ((w * loss + t : ℕ) : ℝ) ≤ 2 * θ * N := by
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hscale := mul_le_mul_of_nonneg_left hloss hw
  have hwt' : (w : ℝ) * t ≤ N := by exact_mod_cast hwt
  have hhost := mul_le_mul_of_nonneg_left hwt' hθ
  simp only [Nat.cast_add,Nat.cast_mul]
  nlinarith

theorem balanced_cluster_error_budget
    (N M t w loss : ℕ) (α : ℝ) (hα : 0 ≤ α)
    (hN : N = 4 * M) (hwt : w * t ≤ N)
    (hloss : 16 * (loss : ℝ) ≤ α * t)
    (hround : 16 * (t : ℝ) ≤ α * N) :
    2 * ((w * loss + t : ℕ) : ℝ) ≤ α * M := by
  have h := cluster_error_budget N t w loss 16 α hα hwt hloss hround
  have hN' : (N : ℝ) = 4 * M := by exact_mod_cast hN
  nlinarith

theorem ec3_cluster_error_budget
    (N M t w loss : ℕ) (μ : ℝ) (hμ : 0 ≤ μ)
    (hN : N = 4 * M) (hwt : w * t ≤ N)
    (hloss : 80 * (loss : ℝ) ≤ μ * t)
    (hround : 80 * (t : ℝ) ≤ μ * N) :
    10 * ((w * loss + t : ℕ) : ℝ) ≤ μ * M := by
  have h := cluster_error_budget N t w loss 80 μ hμ hwt hloss hround
  have hN' : (N : ℝ) = 4 * M := by exact_mod_cast hN
  nlinarith

theorem cluster_error_le_five
    (N M t w loss : ℕ) (θ : ℝ) (hθ : 0 ≤ θ)
    (hN : N = 4 * M) (hwt : w * t ≤ N)
    (hloss : (loss : ℝ) ≤ θ * t)
    (hround : 4 * (t : ℝ) ≤ θ * N) :
    ((w * loss + t : ℕ) : ℝ) ≤ 5 * θ * M := by
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hscale := mul_le_mul_of_nonneg_left hloss hw
  have hwt' : (w : ℝ) * t ≤ N := by exact_mod_cast hwt
  have hhost := mul_le_mul_of_nonneg_left hwt' hθ
  have hN' : (N : ℝ) = 4 * M := by exact_mod_cast hN
  simp only [Nat.cast_add,Nat.cast_mul]
  nlinarith

#print axioms balanced_cluster_error_budget
#print axioms ec3_cluster_error_budget
#print axioms cluster_error_le_five

end MatchingStability
