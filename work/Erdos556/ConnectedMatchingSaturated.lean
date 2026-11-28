import MatchingInduceSupport
import ConnectedMatchingModify
import UniversalMatchingStar

/-!
Componentwise saturation for a graph maximal without a connected matching.
The ordinary matching star theorem is proved in UniversalMatchingStar from
Mathlib's Tutte theorem. New connecting proofs: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

/-- A modification inside a closed vertex set preserves the connected
matching bound if its induced graph preserves the ordinary matching bound. -/
theorem no_hasCM_of_closed_modification
    {V : Type*} [Finite V] (G H : SimpleGraph V) (s : ℕ) (S : Set V)
    (hno : ¬ HasCM G s)
    (hclosed : ∀ u v, u ∈ S → G.Adj u v → v ∈ S)
    (hchange : ∀ u v, H.Adj u v → G.Adj u v ∨ (u ∈ S ∧ v ∈ S))
    (hinside : ∀ M : (H.induce S).Subgraph,
      M.IsMatching → M.verts.ncard < 2*s) :
    ¬ HasCM H s := by
  classical
  rintro ⟨M,hM,hsize,hcon⟩
  by_cases hin : ∃ u ∈ M.verts, u ∈ S
  · obtain ⟨u,hu,huS⟩ := hin
    have hclosedH : ∀ x y, x ∈ S → H.Adj x y → y ∈ S := by
      intro x y hx hxy
      rcases hchange x y hxy with h | h
      · exact hclosed x y hx h
      · exact h.2
    have hMS : M.verts ⊆ S := fun v hv =>
      reachable_mem_of_closed H S hclosedH (hcon u hu v hv) huS
    obtain ⟨N,hN,hcard⟩ := matching_induce_of_verts_subset H M hM S hMS
    have hbound := hinside N hN
    rw [hcard] at hbound
    omega
  · have hout : ∀ u ∈ M.verts, u ∉ S := by
      simpa only [not_exists, not_and] using hin
    let N : G.Subgraph := {
      verts := M.verts
      Adj := M.Adj
      adj_sub := fun {u v} huv => (hchange u v (M.adj_sub huv)).resolve_right
        (fun h => hout u (M.edge_vert huv) h.1)
      edge_vert := M.edge_vert
      symm.symm := fun _ _ h => h.symm }
    apply hno
    refine ⟨N,hM,hsize,?_⟩
    exact fun u hu v hv =>
      reachable_outside_modification G H S hclosed hchange
        (hcon u hu v hv) (hout u hu)

/-- The graph induced by a component of a maximal connected-matching-free
graph is maximal with the corresponding ordinary matching bound. -/
theorem component_maximal_matching_free
    {V : Type*} [Finite V] (G : SimpleGraph V) (s : ℕ)
    (hno : ¬ HasCM G s)
    (hmax : ∀ H : SimpleGraph V, G ≤ H → ¬ HasCM H s → H = G)
    (C : G.ConnectedComponent) (F : SimpleGraph C)
    (hle : C.toSimpleGraph ≤ F)
    (hfree : ∀ M : F.Subgraph, M.IsMatching → M.verts.ncard < 2*s) :
    F = C.toSimpleGraph := by
  classical
  let H := G ⊔ F.spanningCoe
  have hGH : G ≤ H := le_sup_left
  have hind : H.induce C.supp = F := by
    ext x y
    change (G.Adj x.val y.val ∨ F.spanningCoe.Adj x.val y.val) ↔ F.Adj x y
    constructor
    · rintro (h | h)
      · exact hle h
      · exact (SimpleGraph.map_adj_apply (f := Function.Embedding.subtype C.supp)).mp h
    · intro h
      exact Or.inr ((SimpleGraph.map_adj_apply (f := Function.Embedding.subtype C.supp)).mpr h)
  have hHno : ¬ HasCM H s := by
    apply no_hasCM_of_closed_modification G H s C.supp hno
    · exact fun u v hu huv => (C.mem_supp_congr_adj huv).mp hu
    · intro u v huv
      rcases huv with h | h
      · exact Or.inl h
      · exact Or.inr ⟨Subgraph.mem_of_adj_spanningCoe F h,
          Subgraph.mem_of_adj_spanningCoe F h.symm⟩
    · rw [hind]
      exact hfree
  have hHG := hmax H hGH hHno
  rw [hHG] at hind
  exact hind.symm

theorem component_matching_saturated
    {V : Type*} [Finite V] (G : SimpleGraph V) (s : ℕ)
    (hno : ¬ HasCM G s)
    (hmax : ∀ H : SimpleGraph V, G ≤ H → ¬ HasCM H s → H = G)
    (C : G.ConnectedComponent) (F : SimpleGraph C) (hlt : C.toSimpleGraph < F) :
    ∃ M : F.Subgraph, M.IsMatching ∧ 2*s ≤ M.verts.ncard := by
  by_contra! hn
  exact hlt.ne (component_maximal_matching_free G s hno hmax C F hlt.le hn).symm

/-- Every component has universal head vertices and clique tail components,
including components too small to contain the forbidden matching. -/
theorem component_matching_star
    {V : Type*} [Fintype V] (G : SimpleGraph V) (s : ℕ)
    (hno : ¬ HasCM G s)
    (hmax : ∀ H : SimpleGraph V, G ≤ H → ¬ HasCM H s → H = G)
    (C : G.ConnectedComponent) :
    ∃ A : Set C, A ⊆ C.toSimpleGraph.universalVerts ∧
      ∀ D : ((⊤ : C.toSimpleGraph.Subgraph).deleteVerts A).coe.ConnectedComponent,
        ((⊤ : C.toSimpleGraph.Subgraph).deleteVerts A).coe.IsClique D.supp := by
  classical
  by_cases hsize : 2*s ≤ Fintype.card C
  · exact maximal_matching_free_star C.toSimpleGraph s hsize
      (component_matching_bound s hno C)
      (component_matching_saturated G s hno hmax C)
  · have htop : C.toSimpleGraph = ⊤ := by
      symm
      apply component_maximal_matching_free G s hno hmax C ⊤ le_top
      intro M _
      have hcard := Set.ncard_le_card M.verts
      simp only [Nat.card_eq_fintype_card] at hcard
      omega
    refine ⟨Set.univ,?_,?_⟩
    · intro x _ y hxy
      simpa only [htop,SimpleGraph.top_adj] using hxy
    · intro D x _ y _ _
      exact (x.property.2 (Set.mem_univ _)).elim

end MatchingStability

#print axioms MatchingStability.no_hasCM_of_closed_modification
#print axioms MatchingStability.component_matching_saturated
#print axioms MatchingStability.component_matching_star
