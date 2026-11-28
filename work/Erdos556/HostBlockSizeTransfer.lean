import HostBlockLifting

/-!
Explicit additive-error budgets transferring reduced block sizes to the host.
The stronger EC3 margins absorb both discarded clusters and the one-vertex
rounding in equitable classes. Credit: @fqlx.
-/

open Finset

namespace MatchingStability

theorem balanced_block_sizes_of_uniform_error
    {K V : Type*} (T : Fin 4 → Finset K) (U : Fin 4 → Finset V)
    (m M w E : ℕ) (α : ℝ) (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hstage : BalancedBlockSizes T m (α / 2))
    (hlower : ∀ i, w * (T i).card ≤ (U i).card)
    (hscale : M ≤ w * m + E) (hbudget : 2 * (E : ℝ) ≤ α * M) :
    BalancedBlockSizes U M α := by
  intro i
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have he : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left (hstage i) hw
  have hlow : (w : ℝ) * (T i).card ≤ (U i).card := by exact_mod_cast hlower i
  have hq : (M : ℝ) ≤ (w : ℝ) * m + E := by exact_mod_cast hscale
  have hc : 0 ≤ 1 - α / 2 := by linarith
  have hshift := mul_le_mul_of_nonneg_left hq hc
  have hαE := mul_nonneg hα he
  nlinarith

theorem strong_ec3_block_sizes_of_uniform_error
    {K V : Type*} (T : Fin 4 → Finset K) (U : Fin 4 → Finset V)
    (m M w E : ℕ) (μ : ℝ) (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hstage : StrongEC3BlockSizes T m μ)
    (hbounds : ∀ i, w * (T i).card ≤ (U i).card ∧
      (U i).card ≤ w * (T i).card + E)
    (hscaleLower : w * m ≤ M) (hscaleUpper : M ≤ w * m + E)
    (hbudget : 10 * (E : ℝ) ≤ μ * M) :
    EC3BlockSizes U M μ := by
  let a : Fin 4 → ℝ := fun i => (T i).card
  let b : Fin 4 → ℝ := fun i => (U i).card
  let q : ℝ := (w : ℝ) * m
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have he : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hqlo : q ≤ M := by dsimp [q]; exact_mod_cast hscaleLower
  have hqhi : (M : ℝ) ≤ q + E := by dsimp [q]; exact_mod_cast hscaleUpper
  have hB (i : Fin 4) : (w : ℝ) * a i ≤ b i ∧ b i ≤ (w : ℝ) * a i + E := by
    dsimp [a,b]
    constructor
    · exact_mod_cast (hbounds i).1
    · exact_mod_cast (hbounds i).2
  have hsmall : (1 - 7 / 10 * μ) * m ≤ min (a 0) (min (a 1) (a 2)) := hstage.1
  have hD : 2 * μ * m ≤ a 3 := hstage.2.1
  have hgap : max (a 1) (max (a 2) (a 3)) + 2 * μ * m ≤ a 0 := hstage.2.2.1
  have hsum : a 0 + a 3 ≤ (1 + 1 / 5 * μ) * (2 * m) := hstage.2.2.2
  have hsmallBudget : (1 - 4 / 5 * μ) * M ≤ (1 - 7 / 10 * μ) * q := by
    have hc : 0 ≤ 1 - 7 / 10 * μ := by linarith
    have hshift := mul_le_mul_of_nonneg_left hqhi hc
    have hμE := mul_nonneg hμ he
    nlinarith
  have hgapBudget : (E : ℝ) + μ * M ≤ 2 * μ * q := by
    have hshift := mul_le_mul_of_nonneg_left hqhi (by positivity : 0 ≤ 2 * μ)
    have hμE := mul_le_mul_of_nonneg_right hμ₁ he
    nlinarith
  have hsumBudget : (1 + 1 / 5 * μ) * (2 * q) + 2 * E ≤
      (1 + 3 / 10 * μ) * (2 * M) := by
    have hc : 0 ≤ 2 * (1 + 1 / 5 * μ) := by positivity
    have hshift := mul_le_mul_of_nonneg_left hqlo hc
    nlinarith
  have hsmallTransfer (i : Fin 4) (hi : (1 - 7 / 10 * μ) * m ≤ a i) :
      (1 - 4 / 5 * μ) * M ≤ b i := by
    apply hsmallBudget.trans
    calc
      (1 - 7 / 10 * μ) * q = (w : ℝ) * ((1 - 7 / 10 * μ) * m) := by dsimp [q]; ring
      _ ≤ (w : ℝ) * a i := mul_le_mul_of_nonneg_left hi hw
      _ ≤ b i := (hB i).1
  have hgapTransfer (i : Fin 4) (hi : a i + 2 * μ * m ≤ a 0) :
      b i + μ * M ≤ b 0 := by
    have hscaled := mul_le_mul_of_nonneg_left hi hw
    have hiB := (hB i).2
    have hzeroB := (hB 0).1
    dsimp [q] at hgapBudget
    nlinarith
  change (1 - 4 / 5 * μ) * M ≤ min (b 0) (min (b 1) (b 2)) ∧
    μ * M ≤ b 3 ∧ max (b 1) (max (b 2) (b 3)) + μ * M ≤ b 0 ∧
    b 0 + b 3 ≤ (1 + 3 / 10 * μ) * (2 * M)
  refine ⟨?_,?_,?_,?_⟩
  · exact le_min (hsmallTransfer 0 (hsmall.trans (min_le_left _ _)))
      (le_min (hsmallTransfer 1 (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))))
        (hsmallTransfer 2 (hsmall.trans ((min_le_right _ _).trans (min_le_right _ _)))))
  · have hscaled := mul_le_mul_of_nonneg_left hD hw
    have hthree := (hB 3).1
    dsimp [q] at hgapBudget
    nlinarith
  · have ha1 : a 1 ≤ max (a 1) (max (a 2) (a 3)) := le_max_left _ _
    have ha2 : a 2 ≤ max (a 1) (max (a 2) (a 3)) :=
      (le_max_left (a 2) (a 3)).trans (le_max_right _ _)
    have ha3 : a 3 ≤ max (a 1) (max (a 2) (a 3)) :=
      (le_max_right (a 2) (a 3)).trans (le_max_right _ _)
    have h1 := hgapTransfer 1 (by linarith)
    have h2 := hgapTransfer 2 (by linarith)
    have h3 := hgapTransfer 3 (by linarith)
    have hbmax : max (b 1) (max (b 2) (b 3)) ≤ b 0 - μ * M := by
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
    linarith
  · have hscaled := mul_le_mul_of_nonneg_left hsum hw
    have hzero := (hB 0).2
    have hthree := (hB 3).2
    dsimp [q] at hsumBudget
    nlinarith

theorem lifted_host_quarter_error
    {K I V : Type*} [Fintype K] [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V]
    (f : K ↪ I) (parts : I → Finset V)
    (hdis : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (hcover : univ.biUnion parts = univ)
    (w : ℕ) (hsize : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ w + 1)
    (m M : ℕ) (hK : Fintype.card K = 4 * m) (hV : Fintype.card V = 4 * M) :
    w * m ≤ M ∧ M ≤ w * m +
      (w * (Fintype.card I - Fintype.card K) + Fintype.card I) := by
  obtain ⟨hl,hu⟩ := host_card_error f parts hdis hcover w hsize
  rw [hK,hV] at hl hu
  rw [hK]
  constructor <;> nlinarith

theorem balanced_lifted_block_sizes
    {K I V : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V]
    (T : Fin 4 → Finset K) (hT : BlockPartition T) (f : K ↪ I)
    (parts : I → Finset V)
    (hdis : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (hcover : univ.biUnion parts = univ)
    (w : ℕ) (hsize : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ w + 1)
    (m M : ℕ) (hK : Fintype.card K = 4 * m) (hV : Fintype.card V = 4 * M)
    (α : ℝ) (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hstage : BalancedBlockSizes T m (α / 2))
    (hbudget : 2 * ((w * (Fintype.card I - Fintype.card K) + Fintype.card I : ℕ) : ℝ) ≤
      α * (M : ℝ)) :
    BalancedBlockSizes (fun j =>
      (FinitePartitionExtension.extend (fun i => (T i).image f) 0 j).biUnion parts) M α := by
  apply balanced_block_sizes_of_uniform_error T _ m M w
    (w * (Fintype.card I - Fintype.card K) + Fintype.card I) α hα hα₁ hstage
    (fun i => (lifted_block_card_bounds T hT f parts hdis w hsize i).1)
    (lifted_host_quarter_error f parts hdis hcover w hsize m M hK hV).2
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hbudget

theorem strong_ec3_lifted_block_sizes
    {K I V : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V]
    (T : Fin 4 → Finset K) (hT : BlockPartition T) (f : K ↪ I)
    (parts : I → Finset V)
    (hdis : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (hcover : univ.biUnion parts = univ)
    (w : ℕ) (hsize : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ w + 1)
    (m M : ℕ) (hK : Fintype.card K = 4 * m) (hV : Fintype.card V = 4 * M)
    (μ : ℝ) (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hstage : StrongEC3BlockSizes T m μ)
    (hbudget : 10 * ((w * (Fintype.card I - Fintype.card K) + Fintype.card I : ℕ) : ℝ) ≤
      μ * (M : ℝ)) :
    EC3BlockSizes (fun j =>
      (FinitePartitionExtension.extend (fun i => (T i).image f) 0 j).biUnion parts) M μ := by
  obtain ⟨hl,hu⟩ := lifted_host_quarter_error f parts hdis hcover w hsize m M hK hV
  apply strong_ec3_block_sizes_of_uniform_error T _ m M w
    (w * (Fintype.card I - Fintype.card K) + Fintype.card I) μ hμ hμ₁ hstage
    (fun i => lifted_block_uniform_error T hT f parts hdis w hsize i) hl hu
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hbudget

#print axioms balanced_block_sizes_of_uniform_error
#print axioms strong_ec3_block_sizes_of_uniform_error
#print axioms balanced_lifted_block_sizes
#print axioms strong_ec3_lifted_block_sizes

end MatchingStability
