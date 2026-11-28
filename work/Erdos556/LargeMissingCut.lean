import FiniteConnectedMatchingClassification

/-!
Repeated essential-vertex deletion gives a large cut missing one color.
This quantitative step uses the complete finite connected-matching theorem,
with no regularity or asymptotic assumption. Credit: @fqlx.
-/

open SimpleGraph

namespace MatchingStability

universe u

/-- Two disjoint large vertex sets with no graph edge between them. -/
def LargeMissingCut {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ A B : Finset V, Disjoint A B ∧ 2 * r ≤ A.card ∧ 2 * r ≤ B.card ∧
    ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

theorem exists_vertex_killing_CM_of_unique_component
    {V : Type*} [Fintype V] (G : SimpleGraph V) (v₀ : V) (m : ℕ) (hm : 1 ≤ m)
    (hno : ¬ HasCM G (m + 1))
    (hlarge : ∀ C : G.ConnectedComponent, HasCM C.toSimpleGraph m →
      2 * m + 2 ≤ C.supp.ncard)
    (hunique : ∀ C D : G.ConnectedComponent, HasCM C.toSimpleGraph m →
      HasCM D.toSimpleGraph m → C = D) :
    ∃ v : V, ¬ HasCM (G.induce ({v}ᶜ : Set V)) m := by
  classical
  by_cases hCM : HasCM G m
  swap
  · refine ⟨v₀, fun h => hCM (h.map (Embedding.induce _).toHom Subtype.val_injective)⟩
  obtain ⟨C, hC⟩ := hCM.exists_component hm
  have hCsize : 2 * m + 2 ≤ Fintype.card C := by
    rw [← Nat.card_eq_fintype_card]
    change 2 * m + 2 ≤ Nat.card C.supp
    simpa only [Nat.card_coe_set_eq] using hlarge C hC
  have hCno : ¬ HasCM C.toSimpleGraph (m + 1) := fun h =>
    hno (h.map C.toSimpleGraph_hom Subtype.val_injective)
  obtain ⟨v, hv⟩ := exists_essential_vertex_of_no_larger_CM C.toSimpleGraph
    C.connected_toSimpleGraph m hCsize hCno
  refine ⟨v, ?_⟩
  rintro ⟨M, hM, hMsize, hMcon⟩
  let f : (G.induce ({(v : V)}ᶜ : Set V)) →g G := (Embedding.induce _).toHom
  let N := M.map f
  have hN : N.IsMatching := hM.map f Subtype.val_injective
  have hNv : N.verts = Subtype.val '' M.verts := rfl
  have hNsize : 2 * m ≤ N.verts.ncard := by
    rw [hNv, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hMsize
  have hNcon : ∀ u ∈ N.verts, ∀ w ∈ N.verts, G.Reachable u w := by
    simp only [hNv, Set.mem_image]
    rintro u ⟨u', hu', rfl⟩ w ⟨w', hw', rfl⟩
    exact (hMcon u' hu' w' hw').map f
  have hvNot : (v : V) ∉ N.verts := by
    rw [hNv]
    rintro ⟨w, _, hw⟩
    exact w.property hw
  obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero (by omega : N.verts.ncard ≠ 0)
  let D := G.connectedComponentMk u
  have hND : N.verts ⊆ D.supp := by
    intro w hw
    exact ConnectedComponent.sound (hNcon w hw u hu)
  obtain ⟨N_D, hN_D, _, hN_Dcard⟩ := matching_induce_with_verts G N hN D.supp hND
  have hD : HasCM D.toSimpleGraph m :=
    HasCM.of_preconnected D.connected_toSimpleGraph.preconnected N_D hN_D
      (by simpa only [hN_Dcard] using hNsize)
  have hDC : D = C := hunique D C hD hC
  have hNC : N.verts ⊆ C.supp := hDC ▸ hND
  obtain ⟨N_C, hN_C, hN_Cverts, hN_Ccard⟩ := matching_induce_with_verts G N hN C.supp hNC
  have hvC := hv N_C hN_C (by simpa only [hN_Ccard] using hNsize)
  rw [hN_Cverts] at hvC
  exact hvNot hvC


theorem LargeMissingCut.map
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {r : ℕ}
    (h : LargeMissingCut G r) (f : G ↪g H) : LargeMissingCut H r := by
  classical
  obtain ⟨A, B, hAB, hA, hB, hno⟩ := h
  refine ⟨A.map f.toEmbedding, B.map f.toEmbedding, ?_, by simpa using hA,
    by simpa using hB, ?_⟩
  · simpa using hAB
  · intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    exact hno a' ha' b' hb' (f.map_rel_iff.mp hab)

theorem component_size_of_CM
    {V : Type*} [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (C : G.ConnectedComponent) (hC : HasCM C.toSimpleGraph t) :
    2 * t ≤ C.supp.ncard := by
  obtain ⟨M, _, hMsize, _⟩ := hC
  have hbound := Set.ncard_le_card M.verts
  change M.verts.ncard ≤ Nat.card C.supp at hbound
  simp only [Nat.card_coe_set_eq] at hbound
  omega

theorem component_unique_of_no_large_missing_cut
    {V : Type*} [Fintype V] (G : SimpleGraph V) (r t : ℕ) (hrt : r ≤ t)
    (hnoCut : ¬ LargeMissingCut G r)
    (C D : G.ConnectedComponent) (hC : HasCM C.toSimpleGraph t)
    (hD : HasCM D.toSimpleGraph t) : C = D := by
  classical
  by_contra hne
  have hdisj : Disjoint C.supp D.supp := pairwise_disjoint_supp_connectedComponent G hne
  have hCsize := component_size_of_CM G t C hC
  have hDsize := component_size_of_CM G t D hD
  apply hnoCut
  refine ⟨C.supp.toFinset, D.supp.toFinset, ?_, ?_, ?_, ?_⟩
  · simpa using hdisj
  · simpa only [← Set.ncard_eq_toFinset_card'] using (by omega : 2 * r ≤ C.supp.ncard)
  · simpa only [← Set.ncard_eq_toFinset_card'] using (by omega : 2 * r ≤ D.supp.ncard)
  · intro a ha b hb hab
    have hbC := C.mem_supp_of_adj_mem_supp (by simpa using ha) hab
    exact Set.disjoint_left.mp hdisj hbC (by simpa using hb)

theorem component_large_of_no_large_missing_cut
    {V : Type*} [Fintype V] (G : SimpleGraph V) (r t : ℕ) (hrt : r ≤ t)
    (hsize : 2 * r + 2 * (t + 1) ≤ Fintype.card V + 1)
    (hnoCut : ¬ LargeMissingCut G r)
    (C : G.ConnectedComponent) (hC : HasCM C.toSimpleGraph t) :
    2 * t + 2 ≤ C.supp.ncard := by
  classical
  by_contra! hsmall
  have hlower := component_size_of_CM G t C hC
  let A := C.supp.toFinset
  have hAcard : A.card = C.supp.ncard := (Set.ncard_eq_toFinset_card' _).symm
  apply hnoCut
  refine ⟨A, Finset.univ \ A, disjoint_sdiff_self_right, by omega, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  · intro a ha b hb hab
    have hbC := C.mem_supp_of_adj_mem_supp (by simpa [A] using ha) hab
    exact (Finset.mem_sdiff.mp hb).2 (by simpa [A] using hbC)

#print axioms exists_vertex_killing_CM_of_unique_component
#print axioms component_unique_of_no_large_missing_cut
#print axioms component_large_of_no_large_missing_cut

end MatchingStability
