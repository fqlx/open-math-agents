import FiniteExtremalPatterns

/-! Canonical block and colour orders for the two four-core regimes.
Credit: @fqlx. -/

open SimpleGraph Finset
open scoped BigOperators

namespace MatchingStability

theorem four_blocks_disjoint {V : Type*} [DecidableEq V]
    (A B C D : Finset V) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hAD : Disjoint A D) (hBC : Disjoint B C) (hBD : Disjoint B D)
    (hCD : Disjoint C D) :
    ∀ i j : Fin 4, i ≠ j → Disjoint (![A,B,C,D] i) (![A,B,C,D] j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [disjoint_comm]

namespace QuantitativeFourBlockCore

variable {V : Type*} [DecidableEq V] {c : Fin 3 → SimpleGraph V} {m h : ℕ}

def ec1Blocks (p : QuantitativeFourBlockCore c m h) : Fin 4 → Finset V :=
  ![p.X,p.Z,p.Y,p.W]

def ec3Blocks (p : QuantitativeFourBlockCore c m h) : Fin 4 → Finset V :=
  ![p.W,p.X,p.Y,p.Z]

def ec3Colors (p : QuantitativeFourBlockCore c m h) : Equiv.Perm (Fin 3) :=
  ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (0 : Fin 3) 2)).trans p.colors

theorem ec1Blocks_disjoint (p : QuantitativeFourBlockCore c m h) :
    ∀ i j, i ≠ j → Disjoint (p.ec1Blocks i) (p.ec1Blocks j) := by
  exact four_blocks_disjoint p.X p.Z p.Y p.W
    (p.disjointSides.mono subset_union_left subset_union_left) p.disjointXY
    (p.disjointSides.mono subset_union_left subset_union_right)
    (p.disjointSides.mono subset_union_right subset_union_left).symm p.disjointZW
    (p.disjointSides.mono subset_union_right subset_union_right)

theorem ec3Blocks_disjoint (p : QuantitativeFourBlockCore c m h) :
    ∀ i j, i ≠ j → Disjoint (p.ec3Blocks i) (p.ec3Blocks j) := by
  exact four_blocks_disjoint p.W p.X p.Y p.Z
    (p.disjointSides.mono subset_union_left subset_union_right).symm
    (p.disjointSides.mono subset_union_right subset_union_right).symm p.disjointZW.symm
    p.disjointXY (p.disjointSides.mono subset_union_left subset_union_left)
    (p.disjointSides.mono subset_union_right subset_union_left)

theorem ec1Blocks_good (p : QuantitativeFourBlockCore c m h)
    (k : Fin 3) (S T : Finset (Fin 4)) (hJ : (k,S,T) ∈ EC1Joins) :
    ExclusiveBetween c (p.colors k) (S.biUnion p.ec1Blocks) (T.biUnion p.ec1Blocks) := by
  simp only [EC1Joins,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hJ
  rcases hJ with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · simpa [ec1Blocks] using p.redXZ
  · simpa [ec1Blocks] using p.redYW
  · simpa [ec1Blocks] using p.blueXW
  · simpa [ec1Blocks] using p.blueYZ.symm
  · simpa [ec1Blocks] using p.greenXY
  · simpa [ec1Blocks] using p.greenZW

theorem ec3Blocks_good (p : QuantitativeFourBlockCore c m h)
    (k : Fin 3) (S T : Finset (Fin 4)) (hJ : (k,S,T) ∈ EC1Joins) :
    ExclusiveBetween c (p.ec3Colors k) (S.biUnion p.ec3Blocks) (T.biUnion p.ec3Blocks) := by
  simp only [EC1Joins,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hJ
  rcases hJ with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · simpa [ec3Blocks,ec3Colors,Equiv.swap_apply_def] using p.blueXW.symm
  · simpa [ec3Blocks,ec3Colors,Equiv.swap_apply_def] using p.blueYZ
  · simpa [ec3Blocks,ec3Colors,Equiv.swap_apply_def] using p.greenZW.symm
  · simpa [ec3Blocks,ec3Colors,Equiv.swap_apply_def] using p.greenXY
  · simpa [ec3Blocks,ec3Colors,Equiv.swap_apply_def] using p.redYW.symm
  · simpa [ec3Blocks,ec3Colors,Equiv.swap_apply_def] using p.redXZ

theorem ec1Blocks_outside_card [Fintype V] (p : QuantitativeFourBlockCore c m h)
    (hV : Fintype.card V = 4 * m) (hm : 4 * h ≤ m) :
    (FinitePartitionExtension.outside p.ec1Blocks).card = 16 * h := by
  rw [FinitePartitionExtension.outside_card _ p.ec1Blocks_disjoint,hV]
  rw [Fin.sum_univ_four]
  change 4 * m - (p.X.card + p.Z.card + p.Y.card + p.W.card) = 16 * h
  have hXY := p.cardXY
  have hZW := p.cardZW
  omega

theorem ec3Blocks_outside_card [Fintype V] (p : QuantitativeFourBlockCore c m h)
    (hV : Fintype.card V = 4 * m) (hm : 4 * h ≤ m) :
    (FinitePartitionExtension.outside p.ec3Blocks).card = 16 * h := by
  rw [FinitePartitionExtension.outside_card _ p.ec3Blocks_disjoint,hV]
  rw [Fin.sum_univ_four]
  change 4 * m - (p.W.card + p.X.card + p.Y.card + p.Z.card) = 16 * h
  have hXY := p.cardXY
  have hZW := p.cardZW
  omega

end QuantitativeFourBlockCore

#print axioms four_blocks_disjoint
#print axioms QuantitativeFourBlockCore.ec1Blocks_good
#print axioms QuantitativeFourBlockCore.ec3Blocks_good
#print axioms QuantitativeFourBlockCore.ec3Blocks_outside_card

end MatchingStability
