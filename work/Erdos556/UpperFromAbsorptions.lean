import OriginalAbsorptionStatements
import BlockAbsorptionInterface
import ReducedHostExistence
import HostExtremalTransfer

/-!
The final quantifier composition: regularity and finite matching stability
produce one of the three host patterns, and the original absorption theorems
eliminate every pattern. This gives the eventual cycle upper bound directly.
Credit: @fqlx.
-/

open SimpleGraph Filter Finset

namespace MatchingStability

theorem eventual_four_multiple_upper_of_absorptions
    (hEC1 : EC1OriginalInterface.OriginalEC1)
    (hEC2 : OriginalEC2) (hEC3 : OriginalEC3) :
    ∃ L : ℕ, ∀ M : ℕ, L ≤ M →
      ∀ c : Fin 3 → SimpleGraph (Fin (4 * M)),
        (⊤ : SimpleGraph (Fin (4 * M))).IsEdgeColouring c →
        ∃ k, cycleGraph (2 * M) ⊑ c k := by
  classical
  obtain ⟨a₁,ha₁,abs₁⟩ := hEC1
  obtain ⟨a₂,ha₂,abs₂⟩ := hEC2
  obtain ⟨μ₀,hμ₀,abs₃⟩ := hEC3
  let α : ℝ := min a₁ (min a₂ 1)
  have hα : 0 < α := lt_min ha₁ (lt_min ha₂ (by norm_num))
  have hα₁ : α ≤ a₁ := min_le_left _ _
  have hα₂ : α ≤ a₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hαone : α ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  let μ : ℝ := min (μ₀ / 2) (α / 200000)
  have hμ : 0 < μ := lt_min (by positivity) (by positivity)
  have hμ₀' : μ ≤ μ₀ := by
    have hh : μ ≤ μ₀ / 2 := min_le_left _ _
    linarith
  have hμsmall : μ ≤ α / 100000 := by
    have hh : μ ≤ α / 200000 := min_le_right _ _
    linarith
  obtain ⟨δ,hδ,abs₃'⟩ := abs₃ μ hμ hμ₀'
  obtain ⟨θ,d,p⟩ := exists_transfer_parameters α μ δ hα hαone hμ hμsmall hδ
  obtain ⟨N₁,hN₁⟩ := Filter.eventually_atTop.mp (abs₁ α hα hα₁)
  obtain ⟨N₂,hN₂⟩ := Filter.eventually_atTop.mp (abs₂ α hα hα₂)
  obtain ⟨N₃,hN₃⟩ := Filter.eventually_atTop.mp abs₃'
  obtain ⟨M₀,hM₀⟩ := eventual_reduced_host_dichotomy α μ δ θ d p
  let L := max M₀ (max N₁ (max N₂ N₃))
  refine ⟨L,?_⟩
  intro M hM c hc
  letI : ∀ k, DecidableRel (c k).Adj := fun _ => Classical.decRel _
  have hMM₀ : M₀ ≤ M := (le_max_left _ _).trans hM
  have hRest : max N₁ (max N₂ N₃) ≤ M := (le_max_right _ _).trans hM
  have hMN₁ : N₁ ≤ M := (le_max_left _ _).trans hRest
  have hMN₂ : N₂ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hRest)
  have hMN₃ : N₃ ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hRest)
  have heven : Even (2 * M) := ⟨M,by omega⟩
  have h₁ := hN₁ (2 * M) (by omega) heven
  have h₂ := hN₂ (2 * M) (by omega) heven
  have h₃ := hN₃ (2 * M) (by omega) heven δ hδ le_rfl
  rw [show 2 * (2 * M) = 4 * M by omega] at h₁ h₂ h₃
  have half_double (x : ℝ) : x * (2 * (M : ℝ)) / 2 = x * M := by ring
  rcases hM₀ M hMM₀ c hc with hcycle | hdata
  · exact hcycle
  · obtain ⟨D⟩ := hdata
    rcases D.to_host_extremal p hc with hFirst | hSecond | hThird
    · obtain ⟨σ,U,hU,hsize,hdensity⟩ := hFirst
      apply absorption_of_block_partition (4 * M) (2 * M) α EC1Joins
        (fun a => ∀ j, (1 - α) * (M : ℝ) ≤ a j) ?_ c hc σ U hU hsize hdensity
      intro c' hc' f hs hd
      apply h₁ c' hc' f ?_ hd
      intro j
      simpa only [Nat.cast_mul,Nat.cast_ofNat,half_double] using hs j
    · obtain ⟨σ,U,hU,hsize,hdensity⟩ := hSecond
      apply absorption_of_block_partition (4 * M) (2 * M) α EC2Joins
        (fun a => ∀ j, (1 - α) * (M : ℝ) ≤ a j) ?_ c hc σ U hU hsize hdensity
      intro c' hc' f hs hd
      apply h₂ c' hc' f ?_ hd
      intro j
      simpa only [Nat.cast_mul,Nat.cast_ofNat,half_double] using hs j
    · obtain ⟨σ,U,hU,hsize,hdensity⟩ := hThird
      apply absorption_of_block_partition (4 * M) (2 * M) δ EC1Joins
        (fun a =>
          (1 - 4 / 5 * μ) * (M : ℝ) ≤ min (a 0) (min (a 1) (a 2)) ∧
          μ * M ≤ a 3 ∧
          max (a 1) (max (a 2) (a 3)) + μ * M ≤ a 0 ∧
          a 0 + a 3 ≤ (1 + 3 / 10 * μ) * (2 * M))
        ?_ c hc σ U hU hsize hdensity
      intro c' hc' f hs hd
      apply h₃ c' hc' f ?_ hd
      simpa only [Nat.cast_mul,Nat.cast_ofNat,half_double] using hs

theorem eventual_upper_of_absorptions
    (hEC1 : EC1OriginalInterface.OriginalEC1)
    (hEC2 : OriginalEC2) (hEC3 : OriginalEC3) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∀ c : Fin 3 → SimpleGraph (Fin (2 * n)),
        (⊤ : SimpleGraph (Fin (2 * n))).IsEdgeColouring c →
        ∃ k, cycleGraph n ⊑ c k := by
  obtain ⟨L,hL⟩ := eventual_four_multiple_upper_of_absorptions hEC1 hEC2 hEC3
  filter_upwards [Filter.eventually_ge_atTop (2 * L)] with n hn
  intro heven
  obtain ⟨M,rfl⟩ := heven
  have hlen : M + M = 2 * M := by omega
  rw [hlen,show 2 * (2 * M) = 4 * M by omega]
  exact hL M (by omega)

#print axioms eventual_four_multiple_upper_of_absorptions
#print axioms eventual_upper_of_absorptions

end MatchingStability
