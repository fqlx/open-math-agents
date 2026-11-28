import ConnectedMatchingSupport

open SimpleGraph Set

namespace MatchingStability

/-- Restrict a matching to a vertex set containing all its vertices, without
changing the number of covered vertices. -/
theorem matching_induce_of_verts_subset
    {V : Type*} (G : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching)
    (S : Set V) (hMS : M.verts ⊆ S) :
    ∃ N : (G.induce S).Subgraph, N.IsMatching ∧ N.verts.ncard=M.verts.ncard := by
  let N : (G.induce S).Subgraph := {
    verts := Subtype.val ⁻¹' M.verts
    Adj := fun u v => M.Adj u.val v.val
    adj_sub := fun h => M.adj_sub h
    edge_vert := fun h => M.edge_vert h
    symm.symm := fun _ _ h => h.symm }
  refine ⟨N,?_,?_⟩
  · intro v hv
    obtain ⟨w,hvw,huniq⟩ := hM hv
    refine ⟨⟨w,hMS (M.edge_vert hvw.symm)⟩,hvw,?_⟩
    intro z hz
    apply Subtype.ext
    exact huniq z hz
  · apply Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
    intro v hv
    exact ⟨⟨v,hMS hv⟩,rfl⟩

theorem not_hasCM_iff_component_bounds
    {V : Type*} [Finite V] (G : SimpleGraph V) (s : ℕ) (hs : 1 ≤ s) :
    ¬ HasCM G s ↔ ∀ C : G.ConnectedComponent,
      ∀ M : C.toSimpleGraph.Subgraph, M.IsMatching → M.verts.ncard < 2*s := by
  constructor
  · exact fun h C M hM => component_matching_bound s h C M hM
  · intro h
    rintro ⟨M,hM,hsize,hcon⟩
    have hpos : 0<M.verts.ncard := by omega
    obtain ⟨v,hv⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
    let C := G.connectedComponentMk v
    have hMC : M.verts ⊆ C.supp := by
      intro u hu
      exact ConnectedComponent.sound (hcon u hu v hv)
    obtain ⟨N,hN,hcard⟩ := matching_induce_of_verts_subset G M hM C.supp hMC
    have hbound := h C N hN
    rw [hcard] at hbound
    omega

end MatchingStability

#print axioms MatchingStability.matching_induce_of_verts_subset
#print axioms MatchingStability.not_hasCM_iff_component_bounds
