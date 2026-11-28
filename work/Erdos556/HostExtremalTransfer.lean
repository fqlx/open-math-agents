import HostReducedData
import LiftedExclusiveDensity
import HostBlockErrorBudgets

/-!
Final transfer from the finite reduced alternatives to the three host
extremal configurations. Size and density estimates use the same lifted
block partition, with omitted clusters assigned to block 0. Credit: @fqlx.
-/

open Finset SimpleGraph

namespace MatchingStability
namespace HostReducedData

variable {M : ℕ} {c : Fin 3 → SimpleGraph (Fin (4 * M))}
  [∀ k, DecidableRel (c k).Adj] {α μ δ θ d : ℝ}

theorem transfer_error_budgets (D : HostReducedData M c α μ δ θ d)
    (p : TransferParameters α μ δ θ d) :
    2 * ((D.w * (D.t - 4 * D.m) + D.t : ℕ) : ℝ) ≤ α * M ∧
      10 * ((D.w * (D.t - 4 * D.m) + D.t : ℕ) : ℝ) ≤ μ * M := by
  have hE := cluster_error_le_five (4 * M) M D.t D.w (D.t - 4 * D.m)
    θ p.theta_pos.le rfl D.weight_bound D.core_loss
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using D.host_rounding)
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hα := mul_le_mul_of_nonneg_right p.theta_alpha hM
  have hμ := mul_le_mul_of_nonneg_right p.theta_mu hM
  have hθM := mul_nonneg p.theta_pos.le hM
  constructor <;> nlinarith

theorem transfer_balanced (D : HostReducedData M c α μ δ θ d)
    (p : TransferParameters α μ δ θ d)
    (hc : (⊤ : SimpleGraph (Fin (4 * M))).IsEdgeColouring c)
    (σ : Equiv.Perm (Fin 3)) (T : Fin 4 → Finset (Fin (4 * D.m)))
    (hT : BlockPartition T)
    (J : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)))
    (hnonempty : ∀ k S Q, (k,S,Q) ∈ J → S.Nonempty ∧ Q.Nonempty)
    (hs : BalancedBlockSizes T D.m (α / 100))
    (hdensity : ExclusiveDensities D.core_colors σ T (α / 100) J) :
    ∃ U : Fin 4 → Finset (Fin (4 * M)), BlockPartition U ∧
      BalancedBlockSizes U M α ∧ HostDensities c σ U α J := by
  let U : Fin 4 → Finset (Fin (4 * M)) := fun j =>
    (FinitePartitionExtension.extend (fun i => (T i).image D.core_embedding) 0 j).biUnion D.parts
  have hU : BlockPartition U := lifted_blocks_partition T hT D.core_embedding D.parts
    D.parts_disjoint D.parts_cover
  have hstage : BalancedBlockSizes T D.m (α / 2) := by
    intro i
    have hh := hs i
    have hm : (0 : ℝ) ≤ D.m := Nat.cast_nonneg _
    have hαm := mul_nonneg p.alpha_pos.le hm
    nlinarith
  have hbudget : 2 * ((D.w * (Fintype.card (Fin D.t) - Fintype.card (Fin (4 * D.m))) +
      Fintype.card (Fin D.t) : ℕ) : ℝ) ≤ α * M := by
    simpa only [Fintype.card_fin] using (D.transfer_error_budgets p).1
  have hsizes : BalancedBlockSizes U M α := balanced_lifted_block_sizes T hT
    D.core_embedding D.parts D.parts_disjoint D.parts_cover D.w D.parts_size D.m M
    (by simp) (by simp) α p.alpha_pos.le p.alpha_small hstage hbudget
  have hsize2 : ∀ i, D.w ≤ (D.parts i).card ∧ (D.parts i).card ≤ 2 * D.w := by
    intro i
    have hh := D.parts_size i
    have hw := D.w_pos
    exact ⟨hh.1,by omega⟩
  have hden : HostDensities c σ U α J := by
    exact lifted_exclusive_densities c hc D.parts (2 * D.epsilon) d p.d_pos.le
      D.parts_disjoint D.parts_nonempty D.w hsize2 D.irregular D.regular
      D.core_embedding D.core_colors D.preserves σ T hT J hnonempty D.m
      α (α / 100) μ θ p.alpha_pos.le p.mu_pos.le hdensity
      (p.balanced_minimum T D.m hs)
      (by simpa only [Fintype.card_fin] using D.m_lower)
      (by simpa only [Fintype.card_fin] using D.core_loss)
      (by simpa only [Fintype.card_fin] using D.irregular_card)
      le_rfl p.d_alpha p.density_alpha
  exact ⟨U,hU,hsizes,hden⟩

theorem transfer_ec3 (D : HostReducedData M c α μ δ θ d)
    (p : TransferParameters α μ δ θ d)
    (hc : (⊤ : SimpleGraph (Fin (4 * M))).IsEdgeColouring c)
    (σ : Equiv.Perm (Fin 3)) (T : Fin 4 → Finset (Fin (4 * D.m)))
    (hT : BlockPartition T) (hs : StrongEC3BlockSizes T D.m μ)
    (hdensity : ExclusiveDensities D.core_colors σ T (δ / 100) EC1Joins) :
    ∃ U : Fin 4 → Finset (Fin (4 * M)), BlockPartition U ∧
      EC3BlockSizes U M μ ∧ HostDensities c σ U δ EC1Joins := by
  let U : Fin 4 → Finset (Fin (4 * M)) := fun j =>
    (FinitePartitionExtension.extend (fun i => (T i).image D.core_embedding) 0 j).biUnion D.parts
  have hU : BlockPartition U := lifted_blocks_partition T hT D.core_embedding D.parts
    D.parts_disjoint D.parts_cover
  have hbudget : 10 * ((D.w * (Fintype.card (Fin D.t) - Fintype.card (Fin (4 * D.m))) +
      Fintype.card (Fin D.t) : ℕ) : ℝ) ≤ μ * M := by
    simpa only [Fintype.card_fin] using (D.transfer_error_budgets p).2
  have hsizes : EC3BlockSizes U M μ := strong_ec3_lifted_block_sizes T hT
    D.core_embedding D.parts D.parts_disjoint D.parts_cover D.w D.parts_size D.m M
    (by simp) (by simp) μ p.mu_pos.le p.mu_le_one hs hbudget
  have hsize2 : ∀ i, D.w ≤ (D.parts i).card ∧ (D.parts i).card ≤ 2 * D.w := by
    intro i
    have hh := D.parts_size i
    have hw := D.w_pos
    exact ⟨hh.1,by omega⟩
  have hden : HostDensities c σ U δ EC1Joins := by
    exact lifted_exclusive_densities c hc D.parts (2 * D.epsilon) d p.d_pos.le
      D.parts_disjoint D.parts_nonempty D.w hsize2 D.irregular D.regular
      D.core_embedding D.core_colors D.preserves σ T hT EC1Joins EC1Joins_nonempty D.m
      δ (δ / 100) μ θ p.delta_pos.le p.mu_pos.le hdensity
      (p.strong_ec3_minimum T D.m hs)
      (by simpa only [Fintype.card_fin] using D.m_lower)
      (by simpa only [Fintype.card_fin] using D.core_loss)
      (by simpa only [Fintype.card_fin] using D.irregular_card)
      le_rfl p.d_delta p.density_delta
  exact ⟨U,hU,hsizes,hden⟩

theorem to_host_extremal (D : HostReducedData M c α μ δ θ d)
    (p : TransferParameters α μ δ θ d)
    (hc : (⊤ : SimpleGraph (Fin (4 * M))).IsEdgeColouring c) :
    HostEC1 M c α ∨ HostEC2 M c α ∨ HostEC3 M c μ δ := by
  rcases D.alternatives with h1 | h2 | h3
  · obtain ⟨σ,T,hT,hs,hd⟩ := h1
    obtain ⟨U,hU,hsize,hdensity⟩ := D.transfer_balanced p hc σ T hT EC1Joins
      EC1Joins_nonempty hs hd
    exact Or.inl ⟨σ,U,hU,hsize,hdensity⟩
  · obtain ⟨σ,T,hT,hs,hd⟩ := h2
    obtain ⟨U,hU,hsize,hdensity⟩ := D.transfer_balanced p hc σ T hT EC2Joins
      EC2Joins_nonempty hs hd
    exact Or.inr (Or.inl ⟨σ,U,hU,hsize,hdensity⟩)
  · obtain ⟨σ,T,hT,hs,hd⟩ := h3
    obtain ⟨U,hU,hsize,hdensity⟩ := D.transfer_ec3 p hc σ T hT hs hd
    exact Or.inr (Or.inr ⟨σ,U,hU,hsize,hdensity⟩)

#print axioms transfer_error_budgets
#print axioms transfer_balanced
#print axioms transfer_ec3
#print axioms to_host_extremal

end HostReducedData
end MatchingStability
