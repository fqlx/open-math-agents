import EC1ExceptionPacking

/-!
Graph-level packing interfaces for the finite EC1 terminal certificates.
New proofs developed by @fqlx.
-/

open SimpleGraph Finset

namespace EC1GraphPacking

/-- Enumerate two disjoint finite sets, putting the first set first. -/
theorem ordered_union_embedding {V : Type*} [DecidableEq V]
    (S E : Finset V) (hSE : Disjoint S E) :
    ∃ f : Fin (S.card+E.card) ↪ V,
      (∀ i, i.val < S.card → f i ∈ S) ∧
      (∀ i, S.card ≤ i.val → f i ∈ E) ∧
      (∀ i, f i ∈ S∪E) := by
  classical
  let s := S.equivFin.symm
  let e := E.equivFin.symm
  let f (i : Fin (S.card+E.card)) : V :=
    if h : i.val < S.card then (s ⟨i.val,h⟩).val
    else (e ⟨i.val-S.card,by have := i.isLt; omega⟩).val
  have hf : Function.Injective f := by
    intro i j he
    dsimp only [f] at he
    split at he  <;> split at he
    · have hv := congrArg Fin.val (s.injective (Subtype.ext he))
      exact Fin.ext hv
    · exact (Finset.disjoint_left.mp hSE (s _).property (he.symm ▸ (e _).property)).elim
    · exact (Finset.disjoint_left.mp hSE (s _).property (he ▸ (e _).property)).elim
    · have hv := congrArg Fin.val (e.injective (Subtype.ext he))
      apply Fin.ext
      dsimp only at hv
      omega
  refine ⟨⟨f,hf⟩,?_,?_,?_⟩
  · intro i hi
    change f i ∈ S
    dsimp only [f]
    rw [dif_pos hi]
    exact (s _).property
  · intro i hi
    change f i ∈ E
    dsimp only [f]
    rw [dif_neg (by omega)]
    exact (e _).property
  · intro i
    change f i ∈ S∪E
    dsimp only [f]
    split
    · exact mem_union_left _ (s _).property
    · exact mem_union_right _ (e _).property

end EC1GraphPacking

#print axioms EC1GraphPacking.ordered_union_embedding
