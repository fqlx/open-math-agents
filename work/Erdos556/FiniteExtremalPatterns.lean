import QuantitativeThreeColourCore
import FinitePartitionExtension

/-!
Finite extremal patterns with exclusive reduced-graph pairs. The six-pair
convention agrees with Benevides–Skokan's EC1/EC3 absorption interfaces; EC2
uses a clique split as blocks 0 and 1. Credit: @fqlx.
-/

open SimpleGraph Finset

namespace MatchingStability

def EC1Joins : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)) :=
  [(0,{0},{1}),(0,{2},{3}),(1,{0},{3}),(1,{1},{2}),(2,{0},{2}),(2,{1},{3})]

def EC2Joins : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)) :=
  [(0,{0},{1}),(1,{0,1},{2}),(2,{0,1},{3})]

def BlockPartition {V : Type*} [Fintype V] [DecidableEq V]
    (T : Fin 4 → Finset V) : Prop :=
  (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧ Finset.univ.biUnion T = Finset.univ

noncomputable def badExclusiveCount {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (k : Fin 3) (A B : Finset V) : ℕ := by
  classical
  exact ((A.product B).filter (fun p => ¬ Exclusive c k p.1 p.2)).card

def ExclusiveDensities {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (σ : Equiv.Perm (Fin 3))
    (T : Fin 4 → Finset V) (β : ℝ)
    (J : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4))) : Prop :=
  ∀ k S U, (k,S,U) ∈ J →
    (badExclusiveCount c (σ k) (S.biUnion T) (U.biUnion T) : ℝ) ≤
      β * (S.biUnion T).card * (U.biUnion T).card

def BalancedBlockSizes {V : Type*} (T : Fin 4 → Finset V) (m : ℕ) (α : ℝ) : Prop :=
  ∀ i, (1 - α) * m ≤ ((T i).card : ℝ)

def EC3BlockSizes {V : Type*} (T : Fin 4 → Finset V) (m : ℕ) (μ : ℝ) : Prop :=
  let a : Fin 4 → ℝ := fun i => (T i).card
  (1 - 4 / 5 * μ) * m ≤ min (a 0) (min (a 1) (a 2)) ∧
    μ * m ≤ a 3 ∧ max (a 1) (max (a 2) (a 3)) + μ * m ≤ a 0 ∧
    a 0 + a 3 ≤ (1 + 3 / 10 * μ) * (2 * m)

def StrongEC3BlockSizes {V : Type*} (T : Fin 4 → Finset V) (m : ℕ) (μ : ℝ) : Prop :=
  let a : Fin 4 → ℝ := fun i => (T i).card
  (1 - 7 / 10 * μ) * m ≤ min (a 0) (min (a 1) (a 2)) ∧
    2 * μ * m ≤ a 3 ∧ max (a 1) (max (a 2) (a 3)) + 2 * μ * m ≤ a 0 ∧
    a 0 + a 3 ≤ (1 + 1 / 5 * μ) * (2 * m)

def FiniteEC1 {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (m : ℕ) (α : ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (T : Fin 4 → Finset V),
    BlockPartition T ∧ BalancedBlockSizes T m α ∧ ExclusiveDensities c σ T α EC1Joins

def FiniteEC2 {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (m : ℕ) (α : ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (T : Fin 4 → Finset V),
    BlockPartition T ∧ BalancedBlockSizes T m α ∧ ExclusiveDensities c σ T α EC2Joins

def FiniteEC3 {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (m : ℕ) (μ δ : ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (T : Fin 4 → Finset V),
    BlockPartition T ∧ EC3BlockSizes T m μ ∧ ExclusiveDensities c σ T δ EC1Joins

def StrongFiniteEC3 {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (m : ℕ) (μ δ : ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (T : Fin 4 → Finset V),
    BlockPartition T ∧ StrongEC3BlockSizes T m μ ∧ ExclusiveDensities c σ T δ EC1Joins

theorem StrongEC3BlockSizes.toEC3 {V : Type*} {T : Fin 4 → Finset V} {m : ℕ} {μ : ℝ}
    (hμ : 0 ≤ μ) (h : StrongEC3BlockSizes T m μ) : EC3BlockSizes T m μ := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  rcases h with ⟨h0,h1,h2,h3⟩
  refine ⟨?_,?_,?_,?_⟩ <;> dsimp at * <;> nlinarith

theorem StrongFiniteEC3.toEC3 {V : Type*} [Fintype V] [DecidableEq V]
    {c : Fin 3 → SimpleGraph V} {m : ℕ} {μ δ : ℝ}
    (hμ : 0 ≤ μ) (h : StrongFiniteEC3 c m μ δ) : FiniteEC3 c m μ δ := by
  obtain ⟨σ,T,hT,hs,hd⟩ := h
  exact ⟨σ,T,hT,hs.toEC3 hμ,hd⟩

theorem EC1Joins_nonempty (k : Fin 3) (S T : Finset (Fin 4))
    (h : (k,S,T) ∈ EC1Joins) : S.Nonempty ∧ T.Nonempty := by
  simp only [EC1Joins,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp

theorem EC2Joins_nonempty (k : Fin 3) (S T : Finset (Fin 4))
    (h : (k,S,T) ∈ EC2Joins) : S.Nonempty ∧ T.Nonempty := by
  simp only [EC2Joins,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp

theorem extend_is_partition {V : Type*} [Fintype V] [DecidableEq V]
    (W : Fin 4 → Finset V) (j : Fin 4)
    (hdis : ∀ i k, i ≠ k → Disjoint (W i) (W k)) :
    BlockPartition (FinitePartitionExtension.extend W j) :=
  ⟨FinitePartitionExtension.extend_disjoint W j hdis,
    FinitePartitionExtension.extend_cover W j⟩

theorem extended_exclusive_densities {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (σ : Equiv.Perm (Fin 3))
    (W : Fin 4 → Finset V) (j : Fin 4) (β ℓ : ℝ)
    (J : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)))
    (hβ : 0 ≤ β) (hℓ : 0 ≤ ℓ)
    (hlower : ∀ i, ℓ ≤ ((W i).card : ℝ))
    (hne : ∀ k S T, (k,S,T) ∈ J → S.Nonempty ∧ T.Nonempty)
    (hgood : ∀ k S T, (k,S,T) ∈ J →
      ExclusiveBetween c (σ k) (S.biUnion W) (T.biUnion W))
    (hbudget : 2 * (FinitePartitionExtension.outside W).card * (Fintype.card V : ℝ) ≤ β * ℓ ^ 2) :
    ExclusiveDensities c σ (FinitePartitionExtension.extend W j) β J := by
  classical
  intro k S T hJ
  have hc := FinitePartitionExtension.extended_failures_card_le W j S T
    (Exclusive c (σ k)) (hgood k S T hJ)
  have hcount : (badExclusiveCount c (σ k)
      (S.biUnion (FinitePartitionExtension.extend W j))
      (T.biUnion (FinitePartitionExtension.extend W j)) : ℝ) ≤
      2 * (FinitePartitionExtension.outside W).card * (Fintype.card V : ℝ) := by
    unfold badExclusiveCount
    exact_mod_cast hc
  have hsel : ∀ U : Finset (Fin 4), U.Nonempty →
      ℓ ≤ ((U.biUnion (FinitePartitionExtension.extend W j)).card : ℝ) := by
    intro U hU
    obtain ⟨i,hi⟩ := hU
    have hsub : W i ⊆ U.biUnion (FinitePartitionExtension.extend W j) :=
      (FinitePartitionExtension.subset_extend W j i).trans
        (Finset.subset_biUnion_of_mem _ hi)
    exact (hlower i).trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
  have hS := hsel S (hne k S T hJ).1
  have hT := hsel T (hne k S T hJ).2
  calc
    _ ≤ β * ℓ ^ 2 := hcount.trans hbudget
    _ ≤ β * (S.biUnion (FinitePartitionExtension.extend W j)).card *
        (T.biUnion (FinitePartitionExtension.extend W j)).card := by
      have hh := mul_le_mul hS hT hℓ (Nat.cast_nonneg _)
      have hβh := mul_le_mul_of_nonneg_left hh hβ
      nlinarith

#print axioms StrongEC3BlockSizes.toEC3
#print axioms extended_exclusive_densities

end MatchingStability
