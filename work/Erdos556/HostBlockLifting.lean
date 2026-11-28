import FiniteExtremalPatterns

/-!
Lifting a four-block reduced partition through an injection into an equitable
host partition. Every discarded cluster is assigned to block 0. The formulas
are shared directly with the density-transfer argument. Credit: @fqlx.
-/

open Finset
open scoped BigOperators

namespace MatchingStability

theorem selected_image_union
    {K I : Type*} [DecidableEq K] [DecidableEq I]
    (T : Fin 4 → Finset K) (f : K → I) (A : Finset (Fin 4)) :
    A.biUnion (fun j => (T j).image f) = (A.biUnion T).image f := by
  exact Finset.biUnion_image.symm

theorem image_blocks_disjoint
    {K I : Type*} [Fintype K] [DecidableEq K] [DecidableEq I]
    (T : Fin 4 → Finset K) (hT : BlockPartition T) (f : K ↪ I) :
    ∀ i j, i ≠ j → Disjoint ((T i).image f) ((T j).image f) := by
  intro i j hij
  exact (Finset.disjoint_image f.injective).mpr (hT.1 i j hij)

theorem outside_image_blocks_card
    {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    (T : Fin 4 → Finset K) (hT : BlockPartition T) (f : K ↪ I) :
    (FinitePartitionExtension.outside (fun j => (T j).image f)).card =
      Fintype.card I - Fintype.card K := by
  rw [FinitePartitionExtension.outside,
    card_sdiff_of_subset (subset_univ _),card_univ,
    selected_image_union,hT.2,card_image_of_injective _ f.injective,card_univ]

theorem lifted_cluster_block_card
    {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    (T : Fin 4 → Finset K) (hT : BlockPartition T) (f : K ↪ I) (j : Fin 4) :
    (FinitePartitionExtension.extend (fun i => (T i).image f) 0 j).card =
      (T j).card + if j = 0 then Fintype.card I - Fintype.card K else 0 := by
  rw [FinitePartitionExtension.extend_card,
    card_image_of_injective _ f.injective,outside_image_blocks_card T hT f]

theorem union_parts_card
    {I V : Type*} [DecidableEq I] [DecidableEq V]
    (parts : I → Finset V)
    (hdis : Pairwise (fun i j => Disjoint (parts i) (parts j))) (A : Finset I) :
    (A.biUnion parts).card = ∑ i ∈ A, (parts i).card := by
  exact card_biUnion (fun i _ j _ hij => hdis hij)

theorem union_parts_card_bounds
    {I V : Type*} [DecidableEq I] [DecidableEq V]
    (parts : I → Finset V)
    (hdis : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (w : ℕ) (hsize : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ w + 1)
    (A : Finset I) :
    w * A.card ≤ (A.biUnion parts).card ∧
      (A.biUnion parts).card ≤ (w + 1) * A.card := by
  rw [union_parts_card parts hdis]
  constructor
  · calc
      _ = ∑ i ∈ A, w := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ A, (parts i).card := sum_le_sum (fun i _ => (hsize i).1)
  · calc
      _ ≤ ∑ i ∈ A, (w + 1) := sum_le_sum (fun i _ => (hsize i).2)
      _ = _ := by simp [Nat.mul_comm]

theorem lifted_blocks_partition
    {K I V : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V]
    (T : Fin 4 → Finset K) (hT : BlockPartition T) (f : K ↪ I)
    (parts : I → Finset V)
    (hdis : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (hcover : univ.biUnion parts = univ) :
    BlockPartition (fun j =>
      (FinitePartitionExtension.extend (fun i => (T i).image f) 0 j).biUnion parts) := by
  let S := FinitePartitionExtension.extend (fun i => (T i).image f) 0
  have hS : BlockPartition S := extend_is_partition _ 0 (image_blocks_disjoint T hT f)
  constructor
  · intro j k hjk
    apply Finset.disjoint_left.mpr
    intro v hvj hvk
    obtain ⟨a, haj, hva⟩ := mem_biUnion.mp hvj
    obtain ⟨b, hbk, hvb⟩ := mem_biUnion.mp hvk
    have hab : a ≠ b := fun he =>
      Finset.disjoint_left.mp (hS.1 j k hjk) haj (he.symm ▸ hbk)
    exact Finset.disjoint_left.mp (hdis hab) hva hvb
  · apply eq_univ_of_forall
    intro v
    have hv : v ∈ univ.biUnion parts := hcover.symm ▸ mem_univ v
    obtain ⟨a, _, hva⟩ := mem_biUnion.mp hv
    have ha : a ∈ univ.biUnion S := hS.2.symm ▸ mem_univ a
    obtain ⟨j, _, haj⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr ⟨a,haj,hva⟩⟩

theorem lifted_block_card_bounds
    {K I V : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [DecidableEq V]
    (T : Fin 4 → Finset K) (hT : BlockPartition T) (f : K ↪ I)
    (parts : I → Finset V)
    (hdis : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (w : ℕ) (hsize : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ w + 1)
    (j : Fin 4) :
    let U := (FinitePartitionExtension.extend (fun i => (T i).image f) 0 j).biUnion parts
    w * (T j).card ≤ U.card ∧ U.card ≤
      (w + 1) * ((T j).card + if j = 0 then Fintype.card I - Fintype.card K else 0) := by
  dsimp only
  obtain ⟨hl,hu⟩ := union_parts_card_bounds parts hdis w hsize
    (FinitePartitionExtension.extend (fun i => (T i).image f) 0 j)
  rw [lifted_cluster_block_card T hT f j] at hl hu
  exact ⟨(Nat.mul_le_mul_left w (Nat.le_add_right _ _)).trans hl,hu⟩

theorem lifted_block_uniform_error
    {K I V : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [DecidableEq V]
    (T : Fin 4 → Finset K) (hT : BlockPartition T) (f : K ↪ I)
    (parts : I → Finset V)
    (hdis : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (w : ℕ) (hsize : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ w + 1)
    (j : Fin 4) :
    let U := (FinitePartitionExtension.extend (fun i => (T i).image f) 0 j).biUnion parts
    w * (T j).card ≤ U.card ∧ U.card ≤
      w * (T j).card + (w * (Fintype.card I - Fintype.card K) + Fintype.card I) := by
  dsimp only
  obtain ⟨hl,hu⟩ := lifted_block_card_bounds T hT f parts hdis w hsize j
  have hTK : (T j).card ≤ Fintype.card K := card_le_univ _
  have hKI : Fintype.card K ≤ Fintype.card I := Fintype.card_le_of_injective f f.injective
  have hsum : Fintype.card K + (Fintype.card I - Fintype.card K) = Fintype.card I := by omega
  refine ⟨hl,hu.trans ?_⟩
  split_ifs <;> nlinarith

theorem host_card_error
    {K I V : Type*} [Fintype K] [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V]
    (f : K ↪ I) (parts : I → Finset V)
    (hdis : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (hcover : univ.biUnion parts = univ)
    (w : ℕ) (hsize : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ w + 1) :
    w * Fintype.card K ≤ Fintype.card V ∧ Fintype.card V ≤
      w * Fintype.card K + (w * (Fintype.card I - Fintype.card K) + Fintype.card I) := by
  obtain ⟨hl,hu⟩ := union_parts_card_bounds parts hdis w hsize univ
  rw [hcover,card_univ,card_univ] at hl hu
  have hKI : Fintype.card K ≤ Fintype.card I := Fintype.card_le_of_injective f f.injective
  have hsum : Fintype.card K + (Fintype.card I - Fintype.card K) = Fintype.card I := by omega
  refine ⟨(Nat.mul_le_mul_left w hKI).trans hl,?_⟩
  nlinarith

#print axioms selected_image_union
#print axioms lifted_blocks_partition
#print axioms lifted_block_card_bounds
#print axioms lifted_block_uniform_error
#print axioms host_card_error

end MatchingStability
