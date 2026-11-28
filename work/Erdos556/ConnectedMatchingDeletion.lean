import UniversalMatchingStar
import ConnectedMatchingSupport

/-!
Deleting one essential vertex from the unique component containing a large
connected matching. This is the induction step's matching-theoretic input.
Credit: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

theorem matching_card_even
    {V : Type*} [Fintype V] {G : SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching) :
    Even M.verts.ncard := by
  classical
  simpa only [← Set.ncard_eq_toFinset_card'] using hM.even_card

theorem matching_card_le_of_lt_two_succ
    {V : Type*} [Fintype V] {G : SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching)
    (m : ℕ) (hcard : M.verts.ncard < 2 * (m + 1)) : M.verts.ncard ≤ 2 * m := by
  obtain ⟨k, hk⟩ := matching_card_even M hM
  omega

theorem exists_essential_vertex_of_no_larger_CM
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (m : ℕ) (hsize : 2 * m + 2 ≤ Fintype.card V) (hno : ¬ HasCM G (m + 1)) :
    ∃ v : V, ∀ M : G.Subgraph, M.IsMatching →
      2 * m ≤ M.verts.ncard → v ∈ M.verts := by
  apply exists_essential_vertex G hG m hsize
  intro M hM
  exact matching_card_le_of_lt_two_succ M hM m
    ((not_hasCM_iff_of_preconnected (m + 1) hG.preconnected).mp hno M hM)

theorem matching_induce_with_verts
    {V : Type*} (G : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching)
    (S : Set V) (hMS : M.verts ⊆ S) :
    ∃ N : (G.induce S).Subgraph, N.IsMatching ∧
      N.verts = Subtype.val ⁻¹' M.verts ∧ N.verts.ncard = M.verts.ncard := by
  let N : (G.induce S).Subgraph := {
    verts := Subtype.val ⁻¹' M.verts
    Adj := fun u v => M.Adj u.val v.val
    adj_sub := fun h => M.adj_sub h
    edge_vert := fun h => M.edge_vert h
    symm.symm := fun _ _ h => h.symm }
  refine ⟨N, ?_, rfl, ?_⟩
  · intro v hv
    obtain ⟨w, hvw, huniq⟩ := hM hv
    refine ⟨⟨w, hMS hvw.snd_mem⟩, hvw, ?_⟩
    intro z hz
    exact Subtype.ext (huniq z hz)
  · apply Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
    intro v hv
    exact ⟨⟨v, hMS hv⟩, rfl⟩

theorem HasCM.exists_component
    {V : Type*} {G : SimpleGraph V} {s : ℕ} (hs : 1 ≤ s) (h : HasCM G s) :
    ∃ C : G.ConnectedComponent, HasCM C.toSimpleGraph s := by
  obtain ⟨M, hM, hsize, hcon⟩ := h
  obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (by omega : M.verts.ncard ≠ 0)
  let C := G.connectedComponentMk v
  have hMC : M.verts ⊆ C.supp := by
    intro u hu
    exact ConnectedComponent.sound (hcon u hu v hv)
  obtain ⟨N, hN, _, hcard⟩ := matching_induce_with_verts G M hM C.supp hMC
  refine ⟨C, HasCM.of_preconnected C.connected_toSimpleGraph.preconnected N hN ?_⟩
  simpa only [hcard] using hsize

theorem component_unique_of_large_CM_components
    {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (hsize : Fintype.card V ≤ 4 * m + 3)
    (hlarge : ∀ C : G.ConnectedComponent, HasCM C.toSimpleGraph m →
      2 * m + 2 ≤ C.supp.ncard)
    (C D : G.ConnectedComponent) (hC : HasCM C.toSimpleGraph m)
    (hD : HasCM D.toSimpleGraph m) : C = D := by
  by_contra hne
  have hd : Disjoint C.supp D.supp := pairwise_disjoint_supp_connectedComponent G hne
  have hc := hlarge C hC
  have hd' := hlarge D hD
  have hsum := Set.ncard_union_eq hd
  have hbound := Set.ncard_le_card (C.supp ∪ D.supp)
  simp only [Nat.card_eq_fintype_card] at hbound
  omega

theorem exists_vertex_killing_CM
    {V : Type*} [Fintype V] (G : SimpleGraph V) (v₀ : V) (m : ℕ) (hm : 1 ≤ m)
    (hsize : Fintype.card V ≤ 4 * m + 3) (hno : ¬ HasCM G (m + 1))
    (hlarge : ∀ C : G.ConnectedComponent, HasCM C.toSimpleGraph m →
      2 * m + 2 ≤ C.supp.ncard) :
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
  have hDC : D = C := component_unique_of_large_CM_components G m hsize hlarge D C hD hC
  have hNC : N.verts ⊆ C.supp := hDC ▸ hND
  obtain ⟨N_C, hN_C, hN_Cverts, hN_Ccard⟩ := matching_induce_with_verts G N hN C.supp hNC
  have hvC := hv N_C hN_C (by simpa only [hN_Ccard] using hNsize)
  rw [hN_Cverts] at hvC
  exact hvNot hvC

#print axioms exists_essential_vertex_of_no_larger_CM
#print axioms HasCM.exists_component
#print axioms exists_vertex_killing_CM

end MatchingStability
