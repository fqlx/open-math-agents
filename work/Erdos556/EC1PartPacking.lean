import EC1GraphPacking

open SimpleGraph Finset

namespace EC1GraphPacking

/-- Removing the vertices of an injected finite path loses at most its number
of vertices from any prescribed neighborhood. -/
theorem card_neighbors_avoiding_path {V : Type*} [DecidableEq V]
    (A : Finset V) {n : ℕ} (P : Fin n ↪ V)
    (R : V → Prop) [DecidablePred R] :
    (A.filter R).card  ≤  (A.filter (fun a => a ∉ Set.range P ∧ R a)).card+n := by
  classical
  let Q := univ.image P
  have hQ : Q.card=n := by simp [Q,card_image_of_injective _ P.injective]
  have hsub : A.filter R  ⊆  (A.filter (fun a => a ∉ Set.range P ∧ R a))∪Q := by
    intro a ha
    by_cases h : a ∈ Set.range P
    · obtain ⟨i,rfl⟩ := h
      exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp ha).1,h,(mem_filter.mp ha).2⟩)
  have h := (card_le_card hsub).trans (card_union_le ..)
  rwa [hQ] at h

set_option backward.isDefEq.respectTransparency false in
/-- Put designated weak exceptional vertices before the ordinary exceptional
vertices on both sides, and apply the bilateral packing theorem. -/
theorem cycle_of_ordered_parts {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y A B S T : Finset V) {b t : ℕ}
    (hb : 2 ≤ b) (hk : S.card+(X\A).card ≤ b) (hl : T.card+(Y\B).card+1 ≤ b)
    (hAX : A ⊆ X) (hBY : B ⊆ Y) (hXY : Disjoint X Y)
    (hS : Disjoint S (X∪Y)) (hT : Disjoint T (X∪Y)) (hST : Disjoint S T)
    (hA : b+(T.card+(Y\B).card)+2*t ≤ A.card)
    (hB : b+(S.card+(X\A).card) ≤ B.card)
    (P : Fin (2*t+1) ↪ V) (hPA : ∀i,P i ∈ A)
    (hpath : ∀i : Fin (2*t),G.Adj (P i.castSucc) (P i.succ))
    (hcross : ∀a ∈ A,∀z ∈ B,G.Adj a z)
    (hSdeg : ∀x ∈ S,2*S.card ≤ (B.filter (fun z=>G.Adj x z)).card)
    (hEdeg : ∀x ∈ X\A,2*(S.card+(X\A).card) ≤ (B.filter (fun z=>G.Adj x z)).card)
    (hTdeg : ∀y ∈ T,2*T.card ≤ (A.filter (fun a=>a ∉ Set.range P ∧ G.Adj y a)).card)
    (hFdeg : ∀y ∈ Y\B,2*(T.card+(Y\B).card) ≤ 
      (A.filter (fun a=>a ∉ Set.range P ∧ G.Adj y a)).card) :
    cycleGraph (2*(b+(S.card+(X\A).card)+(T.card+(Y\B).card)+t)) ⊑ G := by
  classical
  have hSX := (disjoint_union_right.mp hS).1
  have hSY := (disjoint_union_right.mp hS).2
  have hTX := (disjoint_union_right.mp hT).1
  have hTY := (disjoint_union_right.mp hT).2
  have hSE : Disjoint S (X\A) := hSX.mono_right sdiff_subset
  have hTF : Disjoint T (Y\B) := hTY.mono_right sdiff_subset
  obtain ⟨x,hxS,hxE,hx⟩ := ordered_union_embedding S (X\A) hSE
  obtain ⟨y,hyT,hyF,hy⟩ := ordered_union_embedding T (Y\B) hTF
  have hfull : Disjoint (X∪S) (Y∪T) := by
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨hXY,hTX.symm⟩,
        disjoint_union_right.mpr ⟨hSY,hST⟩⟩
  have hxfull (i) : x i ∈ X∪S := by
    rcases mem_union.mp (hx i) with h|h
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mp h).1
  have hyfull (i) : y i ∈ Y∪T := by
    rcases mem_union.mp (hy i) with h|h
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mp h).1
  apply EC1PathUnits.cycle_of_bilateral_exception_degrees G hb hk hl A B hA hB x y P
  · exact hXY.mono hAX hBY
  · intro i hi
    rcases mem_union.mp (hx i) with h|h
    · exact Finset.disjoint_left.mp hSX h (hAX hi)
    · exact (mem_sdiff.mp h).2 hi
  · intro i hi
    exact Finset.disjoint_left.mp hfull (mem_union_left _ (hAX hi)) (hyfull i)
  · intro i hi
    exact Finset.disjoint_left.mp hfull (hxfull i) (mem_union_left _ (hBY hi))
  · intro i hi
    rcases mem_union.mp (hy i) with h|h
    · exact Finset.disjoint_left.mp hTY h (hBY hi)
    · exact (mem_sdiff.mp h).2 hi
  · intro i j he
    exact Finset.disjoint_left.mp hfull (hxfull i) (he.symm ▸ hyfull j)
  · exact hPA
  · exact hcross
  · exact hpath
  · intro i
    by_cases hi : i.val < S.card
    · exact (by omega : 2*(i.val+1) ≤ 2*S.card).trans (hSdeg _ (hxS i hi))
    · have hdeg := hEdeg _ (hxE i (by omega))
      have := i.isLt
      omega
  · intro i
    by_cases hi : i.val < T.card
    · exact (by omega : 2*(i.val+1) ≤ 2*T.card).trans (hTdeg _ (hyT i hi))
    · have hdeg := hFdeg _ (hyF i (by omega))
      have := i.isLt
      omega

end EC1GraphPacking

#print axioms EC1GraphPacking.card_neighbors_avoiding_path
#print axioms EC1GraphPacking.cycle_of_ordered_parts
