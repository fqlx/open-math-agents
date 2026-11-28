import ReducedHostExistence
import HostExtremalTransfer
import EC1OriginalInterface

/-!
The stability alternative with its necessary permutation of the three colours.
This interface uses no absorption theorem. It is proved directly from common
regularity, connected-matching stability and host transfer. Credit: @fqlx.
-/

open SimpleGraph Filter Finset

namespace MatchingStability

def PermutedHostStability : Prop :=
  ∃ α₀ μ₀ : ℝ, 0 < α₀ ∧ 0 < μ₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ μ₁ : ℝ, 0 < μ₁ → μ₁ ≤ μ₀ → ∃ μ : ℝ, 0 < μ ∧ μ < μ₁ ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, Even n →
    ∀ c : Fin 3 → SimpleGraph (Fin (2 * n)),
      (⊤ : SimpleGraph (Fin (2 * n))).IsEdgeColouring c →
      (∃ i, cycleGraph n ⊑ c i) ∨
      ∃ (σ : Equiv.Perm (Fin 3)) (f : Fin (2 * n) → Fin 4),
        let a : Fin 4 → ℝ := fun j => Nat.card {v // f v = j}
        let J : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)) :=
          [(0,{0},{1}),(0,{2},{3}),(1,{0},{3}),(1,{1},{2}),(2,{0},{2}),(2,{1},{3})]
        let D := fun (β : ℝ) (L : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4))) =>
          ∀ k S T, (k,S,T) ∈ L →
            (1 - β) * Nat.card {v // f v ∈ S} * Nat.card {v // f v ∈ T} ≤
              (Nat.card {e : Fin (2 * n) × Fin (2 * n) //
                f e.1 ∈ S ∧ f e.2 ∈ T ∧ (c (σ k)).Adj e.1 e.2} : ℝ)
        ((∀ j, (1 - α) * n / 2 ≤ a j) ∧ D α J) ∨
        ((∀ j, (1 - α) * n / 2 ≤ a j) ∧ D α [(0,{0},{1}),(1,{0,1},{2}),(2,{0,1},{3})]) ∨
        (((1 - 4 / 5 * μ) * n / 2 ≤ min (a 0) (min (a 1) (a 2)) ∧
          μ * n / 2 ≤ a 3 ∧ max (a 1) (max (a 2) (a 3)) + μ * n / 2 ≤ a 0 ∧
          a 0 + a 3 ≤ (1 + 3 / 10 * μ) * n) ∧ D δ J)

theorem labeled_density_of_block_partition
    (N : ℕ) (c : Fin 3 → SimpleGraph (Fin N)) [∀ k, DecidableRel (c k).Adj]
    (σ : Equiv.Perm (Fin 3)) (U : Fin 4 → Finset (Fin N))
    (hU : BlockPartition U) (β : ℝ)
    (J : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)))
    (hdense : HostDensities c σ U β J) :
    ∃ f : Fin N → Fin 4,
      (∀ j, Nat.card {v // f v = j} = (U j).card) ∧
      (∀ k S T, (k,S,T) ∈ J →
        (1 - β) * Nat.card {v // f v ∈ S} * Nat.card {v // f v ∈ T} ≤
          (Nat.card {e : Fin N × Fin N //
            f e.1 ∈ S ∧ f e.2 ∈ T ∧ (c (σ k)).Adj e.1 e.2} : ℝ)) := by
  classical
  obtain ⟨f,hf⟩ := FinitePartitionExtension.assignment_of_partition U hU.1 hU.2
  have hsel (S : Finset (Fin 4)) :
      (univ.filter (fun v : Fin N => f v ∈ S)) = S.biUnion U := by
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_biUnion]
    constructor
    · intro h
      exact ⟨f v,h,(hf v (f v)).mp rfl⟩
    · rintro ⟨i,hi,hvi⟩
      exact (hf v i).mpr hvi ▸ hi
  have hcount (S : Finset (Fin 4)) :
      Nat.card {v : Fin N // f v ∈ S} = (S.biUnion U).card := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,hsel]
  refine ⟨f,?_,?_⟩
  · intro j
    simpa only [mem_singleton,Finset.singleton_biUnion] using hcount {j}
  · intro k S T hJ
    have hpair : Nat.card {e : Fin N × Fin N //
        f e.1 ∈ S ∧ f e.2 ∈ T ∧ (c (σ k)).Adj e.1 e.2} =
        ∑ x ∈ S.biUnion U, ((T.biUnion U).filter ((c (σ k)).Adj x)).card := by
      have h := EC1OriginalInterface.relation_count
        (univ.filter (fun v : Fin N => f v ∈ S))
        (univ.filter (fun v : Fin N => f v ∈ T)) ((c (σ k)).Adj)
      simp only [mem_filter,mem_univ,true_and] at h
      rw [hsel S,hsel T] at h
      exact h
    rw [hcount S,hcount T,hpair]
    push_cast
    exact hdense k S T hJ

theorem permuted_host_stability : PermutedHostStability := by
  classical
  refine ⟨1,1,by norm_num,by norm_num,?_⟩
  intro α hα hαone μ₁ hμ₁ _
  let μ : ℝ := min (μ₁ / 2) (α / 200000)
  have hμ : 0 < μ := lt_min (by positivity) (by positivity)
  have hμlt : μ < μ₁ := by
    have h : μ ≤ μ₁ / 2 := min_le_left _ _
    linarith
  have hμsmall : μ ≤ α / 100000 := by
    have h : μ ≤ α / 200000 := min_le_right _ _
    linarith
  refine ⟨μ,hμ,hμlt,?_⟩
  intro δ hδ
  obtain ⟨θ,d,p⟩ := exists_transfer_parameters α μ δ hα hαone hμ hμsmall hδ
  obtain ⟨M₀,hM₀⟩ := eventual_reduced_host_dichotomy α μ δ θ d p
  filter_upwards [eventually_ge_atTop (2 * M₀)] with n hn
  intro heven
  obtain ⟨M,rfl⟩ := heven
  rw [show M + M = 2 * M by omega,show 2 * (2 * M) = 4 * M by omega]
  intro c hc
  letI : ∀ k, DecidableRel (c k).Adj := fun _ => Classical.decRel _
  have half_double (x : ℝ) : x * (2 * (M : ℝ)) / 2 = x * M := by ring
  rcases hM₀ M (by omega) c hc with hcycle | hdata
  · exact Or.inl hcycle
  · right
    obtain ⟨D⟩ := hdata
    rcases D.to_host_extremal p hc with h1 | h2 | h3
    · obtain ⟨σ,U,hU,hs,hd⟩ := h1
      obtain ⟨f,hf,hden⟩ := labeled_density_of_block_partition (4 * M) c σ U hU α EC1Joins hd
      refine ⟨σ,f,Or.inl ⟨?_,hden⟩⟩
      intro j
      simpa only [Nat.cast_mul,Nat.cast_ofNat,half_double,hf] using hs j
    · obtain ⟨σ,U,hU,hs,hd⟩ := h2
      obtain ⟨f,hf,hden⟩ := labeled_density_of_block_partition (4 * M) c σ U hU α EC2Joins hd
      refine ⟨σ,f,Or.inr (Or.inl ⟨?_,hden⟩)⟩
      intro j
      simpa only [Nat.cast_mul,Nat.cast_ofNat,half_double,hf] using hs j
    · obtain ⟨σ,U,hU,hs,hd⟩ := h3
      obtain ⟨f,hf,hden⟩ := labeled_density_of_block_partition (4 * M) c σ U hU δ EC1Joins hd
      refine ⟨σ,f,Or.inr (Or.inr ⟨?_,hden⟩)⟩
      simpa only [EC3BlockSizes,Nat.cast_mul,Nat.cast_ofNat,half_double,hf] using hs

#print axioms labeled_density_of_block_partition
#print axioms permuted_host_stability

end MatchingStability
