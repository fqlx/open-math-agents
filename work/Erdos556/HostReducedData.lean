import ReducedMulticoloring
import FiniteExtremalStability
import TransferParameters

/-!
The checked finite information passed from regularity and completion to the
host transfer and absorption steps. Credit: @fqlx.
-/

open Finset SimpleGraph

namespace MatchingStability

def HostDensities {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (σ : Equiv.Perm (Fin 3)) (U : Fin 4 → Finset V) (β : ℝ)
    (J : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4))) : Prop :=
  ∀ k S T, (k,S,T) ∈ J →
    (1 - β) * ((S.biUnion U).card : ℝ) * (T.biUnion U).card ≤
      ∑ x ∈ S.biUnion U, (((T.biUnion U).filter ((c (σ k)).Adj x)).card : ℝ)

def HostEC1 (M : ℕ) (c : Fin 3 → SimpleGraph (Fin (4 * M)))
    [∀ k, DecidableRel (c k).Adj] (α : ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (U : Fin 4 → Finset (Fin (4 * M))),
    BlockPartition U ∧ BalancedBlockSizes U M α ∧ HostDensities c σ U α EC1Joins

def HostEC2 (M : ℕ) (c : Fin 3 → SimpleGraph (Fin (4 * M)))
    [∀ k, DecidableRel (c k).Adj] (α : ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (U : Fin 4 → Finset (Fin (4 * M))),
    BlockPartition U ∧ BalancedBlockSizes U M α ∧ HostDensities c σ U α EC2Joins

def HostEC3 (M : ℕ) (c : Fin 3 → SimpleGraph (Fin (4 * M)))
    [∀ k, DecidableRel (c k).Adj] (μ δ : ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (U : Fin 4 → Finset (Fin (4 * M))),
    BlockPartition U ∧ EC3BlockSizes U M μ ∧ HostDensities c σ U δ EC1Joins

structure HostReducedData (M : ℕ) (c : Fin 3 → SimpleGraph (Fin (4 * M)))
    [∀ k, DecidableRel (c k).Adj] (α μ δ θ d : ℝ) where
  t : ℕ
  t_pos : 1 ≤ t
  w : ℕ
  w_pos : 1 ≤ w
  epsilon : ℝ
  parts : Fin t → Finset (Fin (4 * M))
  parts_disjoint : Pairwise (fun i j => Disjoint (parts i) (parts j))
  parts_cover : univ.biUnion parts = univ
  parts_size : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ w + 1
  parts_nonempty : ∀ i, (parts i).Nonempty
  weight_bound : w * t ≤ 4 * M
  host_rounding : 4 * (t : ℝ) ≤ θ * (4 * M)
  irregular : Finset (Fin t × Fin t)
  irregular_card : (irregular.card : ℝ) ≤ θ * (t : ℝ) ^ 2
  regular : ∀ u v, u ≠ v → (u,v) ∉ irregular →
    ∀ k, (c k).IsUniform (2 * epsilon) (parts u) (parts v)
  m : ℕ
  m_lower : (t : ℝ) / 5 ≤ m
  core_embedding : Fin (4 * m) ↪ Fin t
  core_colors : Fin 3 → SimpleGraph (Fin (4 * m))
  core_loss : ((t - 4 * m : ℕ) : ℝ) ≤ θ * t
  preserves : ∀ k a b,
    (ReducedMulticoloring.graph c parts (2 * epsilon) d k).Adj
      (core_embedding a) (core_embedding b) → (core_colors k).Adj a b
  alternatives : FiniteEC1 core_colors m (α / 100) ∨
    FiniteEC2 core_colors m (α / 100) ∨ StrongFiniteEC3 core_colors m μ (δ / 100)

end MatchingStability
