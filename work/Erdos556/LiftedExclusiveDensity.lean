import ExclusiveDensityTransfer
import HostBlockLifting

/-!
The density budget for lifting an exclusive extremal partition from a
completed reduced multicolouring to the host graph. Discarded clusters are
assigned to block 0, exactly as in HostBlockLifting. Credit: @fqlx.
-/

open Finset SimpleGraph

namespace MatchingStability

/-- A uniform real budget for reduced-pair failures, discarded clusters and
irregular pairs. The constant 1000 leaves a substantial margin. -/
theorem lifted_exclusive_density_budget
    (A B A₀ B₀ t e bad α β d μ θ : ℝ)
    (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀) (hAold : A₀ ≤ A) (hBold : B₀ ≤ B)
    (ht : 0 ≤ t) (hα : 0 ≤ α) (hμ : 0 ≤ μ)
    (hA : μ * t / 5 ≤ A) (hB : μ * t / 5 ≤ B)
    (he : e ≤ θ * t) (hbad : bad ≤ θ * t ^ 2)
    (hβ : β ≤ α / 100) (hd : d ≤ α / 100)
    (hθ : 1000 * θ ≤ α * μ ^ 2) :
    2 * d * A * B + β * A₀ * B₀ + 2 * e * t + bad ≤ α / 4 * A * B := by
  have hAN : 0 ≤ A := hA₀.trans hAold
  have hBN : 0 ≤ B := hB₀.trans hBold
  have hAB : 0 ≤ A * B := mul_nonneg hAN hBN
  have hAB₀ : 0 ≤ A₀ * B₀ := mul_nonneg hA₀ hB₀
  have hprod : A₀ * B₀ ≤ A * B := mul_le_mul hAold hBold hB₀ hAN
  have hd' := mul_le_mul_of_nonneg_right hd hAB
  have hβ' := mul_le_mul_of_nonneg_right hβ hAB₀
  have hprod' := mul_le_mul_of_nonneg_left hprod (show 0 ≤ α / 100 by positivity)
  have hbase : 0 ≤ μ * t / 5 := by positivity
  have hmin := mul_le_mul hA hB hbase hAN
  have hmin' := mul_le_mul_of_nonneg_left hmin hα
  have hθ' := mul_le_mul_of_nonneg_right hθ (sq_nonneg t)
  have he' := mul_le_mul_of_nonneg_right he ht
  have hnonneg := mul_nonneg hα hAB
  nlinarith

theorem selected_image_subset_extended
    {K I : Type*} [DecidableEq K] [Fintype I] [DecidableEq I]
    (T : Fin 4 → Finset K) (f : K ↪ I) (S : Finset (Fin 4)) :
    (S.biUnion T).image f ⊆
      S.biUnion (FinitePartitionExtension.extend (fun j => (T j).image f) 0) := by
  intro v hv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  obtain ⟨j,hj,haj⟩ := mem_biUnion.mp ha
  exact mem_biUnion.mpr ⟨j,hj,
    FinitePartitionExtension.subset_extend _ 0 j (mem_image_of_mem f haj)⟩

/-- All prescribed joins inherit host density `1-α` from a sufficiently
accurate exclusive reduced partition. The result uses exactly the lifted
block sets from the partition and size-transfer theorems. -/
theorem lifted_exclusive_densities
    {V K I : Type*} [DecidableEq V] [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (parts : I → Finset V) (η d : ℝ) (hd : 0 ≤ d)
    (hdis : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (hne : ∀ i, (parts i).Nonempty)
    (w : ℕ) (hw : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ 2 * w)
    (irregular : Finset (I × I))
    (hreg : ∀ u v, u ≠ v → (u,v) ∉ irregular →
      ∀ j, (c j).IsUniform η (parts u) (parts v))
    (f : K ↪ I) (C : Fin 3 → SimpleGraph K)
    (hpres : ∀ k a b,
      (ReducedMulticoloring.graph c parts η d k).Adj (f a) (f b) → (C k).Adj a b)
    (σ : Equiv.Perm (Fin 3)) (T : Fin 4 → Finset K) (hT : BlockPartition T)
    (L : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)))
    (hnonempty : ∀ k S U, (k,S,U) ∈ L → S.Nonempty ∧ U.Nonempty)
    (m : ℕ) (α β μ θ : ℝ) (hα : 0 ≤ α) (hμ : 0 ≤ μ)
    (hsource : ExclusiveDensities C σ T β L)
    (hlower : ∀ j, μ * m ≤ ((T j).card : ℝ))
    (htm : (Fintype.card I : ℝ) / 5 ≤ m)
    (hloss : ((Fintype.card I - Fintype.card K : ℕ) : ℝ) ≤ θ * Fintype.card I)
    (hirregular : (irregular.card : ℝ) ≤ θ * (Fintype.card I : ℝ) ^ 2)
    (hβsmall : β ≤ α / 100) (hdsmall : d ≤ α / 100)
    (hθsmall : 1000 * θ ≤ α * μ ^ 2) :
    let U : Fin 4 → Finset V := fun j =>
      (FinitePartitionExtension.extend (fun i => (T i).image f) 0 j).biUnion parts
    ∀ k S Q, (k,S,Q) ∈ L →
      (1 - α) * ((S.biUnion U).card : ℝ) * (Q.biUnion U).card ≤
        ∑ x ∈ S.biUnion U, (((Q.biUnion U).filter ((c (σ k)).Adj x)).card : ℝ) := by
  classical
  dsimp only
  intro k S Q hL
  let A₀ := S.biUnion T
  let B₀ := Q.biUnion T
  let blocks := FinitePartitionExtension.extend (fun i => (T i).image f) 0
  let A := S.biUnion blocks
  let B := Q.biUnion blocks
  let e := Fintype.card I - Fintype.card K
  have hAimage : A₀.image f ⊆ A := selected_image_subset_extended T f S
  have hBimage : B₀.image f ⊆ B := selected_image_subset_extended T f Q
  have hAoldNat : A₀.card ≤ A.card := by
    simpa only [card_image_of_injective _ f.injective] using card_le_card hAimage
  have hBoldNat : B₀.card ≤ B.card := by
    simpa only [card_image_of_injective _ f.injective] using card_le_card hBimage
  have hAdiff : (A \ A₀.image f).card ≤ e := by
    have hh := card_le_card
      (FinitePartitionExtension.selected_extension_difference_subset (fun i => (T i).image f) 0 S)
    rw [outside_image_blocks_card T hT f,selected_image_union T f S] at hh
    exact hh
  have hBdiff : (B \ B₀.image f).card ≤ e := by
    have hh := card_le_card
      (FinitePartitionExtension.selected_extension_difference_subset (fun i => (T i).image f) 0 Q)
    rw [outside_image_blocks_card T hT f,selected_image_union T f Q] at hh
    exact hh
  have hselectedLower : ∀ Z : Finset (Fin 4), Z.Nonempty →
      μ * m ≤ ((Z.biUnion T).card : ℝ) := by
    intro Z hZ
    obtain ⟨j,hj⟩ := hZ
    exact (hlower j).trans (Nat.cast_le.mpr
      (card_le_card (subset_biUnion_of_mem T hj)))
  have hA₀lower : μ * m ≤ (A₀.card : ℝ) := hselectedLower S (hnonempty k S Q hL).1
  have hB₀lower : μ * m ≤ (B₀.card : ℝ) := hselectedLower Q (hnonempty k S Q hL).2
  have hAold : (A₀.card : ℝ) ≤ A.card := by exact_mod_cast hAoldNat
  have hBold : (B₀.card : ℝ) ≤ B.card := by exact_mod_cast hBoldNat
  have hmul := mul_le_mul_of_nonneg_left htm hμ
  have hAlower : μ * Fintype.card I / 5 ≤ (A.card : ℝ) := by nlinarith
  have hBlower : μ * Fintype.card I / 5 ≤ (B.card : ℝ) := by nlinarith
  have hnum := lifted_exclusive_density_budget
    A.card B.card A₀.card B₀.card (Fintype.card I) e irregular.card α β d μ θ
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAold hBold (Nat.cast_nonneg _) hα hμ
    hAlower hBlower hloss hirregular hβsmall hdsmall hθsmall
  have hbudget : 2 * d * A.card * B.card +
      (badExclusiveCount C (σ k) A₀ B₀ : ℝ) + 2 * e * Fintype.card I + irregular.card ≤
      α / 4 * A.card * B.card := by
    have hs := hsource k S Q hL
    change (badExclusiveCount C (σ k) A₀ B₀ : ℝ) ≤ β * A₀.card * B₀.card at hs
    linarith
  have hhost := extended_host_density c hc parts η d hd hdis hne w hw irregular hreg
    f C hpres (σ k) A₀ B₀ A B e hAdiff hBdiff α hα hbudget
  simpa only [A,B,blocks,Finset.biUnion_biUnion] using hhost

#print axioms lifted_exclusive_density_budget
#print axioms selected_image_subset_extended
#print axioms lifted_exclusive_densities

end MatchingStability
