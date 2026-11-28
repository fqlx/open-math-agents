import EC1OriginalInterface
import FiniteExtremalPatterns

/-!
Finite-set partitions and color permutations in the original extremal
absorption interfaces. Credit: @fqlx.
-/

open Finset SimpleGraph

namespace MatchingStability

theorem edgeColouring_permute {V : Type*} (c : Fin 3 → SimpleGraph V)
    (hc : (⊤ : SimpleGraph V).IsEdgeColouring c) (σ : Equiv.Perm (Fin 3)) :
    (⊤ : SimpleGraph V).IsEdgeColouring (fun k => c (σ k)) := by
  constructor
  · rw [hc.1]
    exact (Equiv.iSup_comp (g := c) σ).symm
  · intro i j hij
    exact hc.2 (σ i) (σ j) (fun h => hij (σ.injective h))

theorem absorption_of_block_partition
    (N n : ℕ) (β : ℝ)
    (J : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)))
    (P : (Fin 4 → ℝ) → Prop)
    (habs : ∀ c : Fin 3 → SimpleGraph (Fin N),
      (⊤ : SimpleGraph (Fin N)).IsEdgeColouring c →
      ∀ f : Fin N → Fin 4,
        P (fun j => Nat.card {v // f v = j}) →
        (∀ k S T, (k,S,T) ∈ J →
          (1 - β) * Nat.card {v // f v ∈ S} * Nat.card {v // f v ∈ T} ≤
            (Nat.card {e : Fin N × Fin N //
              f e.1 ∈ S ∧ f e.2 ∈ T ∧ (c k).Adj e.1 e.2} : ℝ)) →
        ∃ i, cycleGraph n ⊑ c i)
    (c : Fin 3 → SimpleGraph (Fin N)) [∀ k, DecidableRel (c k).Adj]
    (hc : (⊤ : SimpleGraph (Fin N)).IsEdgeColouring c)
    (σ : Equiv.Perm (Fin 3)) (U : Fin 4 → Finset (Fin N))
    (hU : BlockPartition U) (hP : P (fun j => (U j).card))
    (hdense : ∀ k S T, (k,S,T) ∈ J →
      (1 - β) * ((S.biUnion U).card : ℝ) * (T.biUnion U).card ≤
        ∑ x ∈ S.biUnion U, (((T.biUnion U).filter ((c (σ k)).Adj x)).card : ℝ)) :
    ∃ i, cycleGraph n ⊑ c i := by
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
  have hsingle (i : Fin 4) : Nat.card {v : Fin N // f v = i} = (U i).card := by
    simpa only [mem_singleton,Finset.singleton_biUnion] using hcount {i}
  have hpair (k : Fin 3) (S T : Finset (Fin 4)) :
      Nat.card {e : Fin N × Fin N // f e.1 ∈ S ∧ f e.2 ∈ T ∧
        (c (σ k)).Adj e.1 e.2} =
      ∑ x ∈ S.biUnion U, ((T.biUnion U).filter ((c (σ k)).Adj x)).card := by
    have h := EC1OriginalInterface.relation_count
      (univ.filter (fun v : Fin N => f v ∈ S))
      (univ.filter (fun v : Fin N => f v ∈ T)) ((c (σ k)).Adj)
    simp only [mem_filter,mem_univ,true_and] at h
    rw [hsel S,hsel T] at h
    exact h
  obtain ⟨i,hi⟩ := habs (fun k => c (σ k)) (edgeColouring_permute c hc σ) f (by
      simpa only [hsingle] using hP) (by
    intro k S T hJ
    rw [hcount S,hcount T,hpair k S T]
    push_cast
    exact hdense k S T hJ)
  exact ⟨σ i,hi⟩

end MatchingStability

#print axioms MatchingStability.edgeColouring_permute
#print axioms MatchingStability.absorption_of_block_partition
