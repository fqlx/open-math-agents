import ConnectedMatchingSaturated
import MatchingStarLabels

/-!
Finite vertex labels for saturated connected-matching-free graphs.  Component
labels are the actual connected components, while every tail label is an
optional original vertex. New proof: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

theorem component_star_representation
    {V : Type*} (G : SimpleGraph V)
    (hstar : ∀ C : G.ConnectedComponent,
      ∃ A : Set C, A ⊆ C.toSimpleGraph.universalVerts ∧
        ∀ D : ((⊤ : C.toSimpleGraph.Subgraph).deleteVerts A).coe.ConnectedComponent,
          ((⊤ : C.toSimpleGraph.Subgraph).deleteVerts A).coe.IsClique D.supp) :
    ∃ head : V → Prop, ∃ leaf : V → Option V,
      ∀ u v, G.Adj u v ↔ u ≠ v ∧ G.connectedComponentMk u = G.connectedComponentMk v ∧
        (head u ∨ head v ∨ leaf u = leaf v) := by
  classical
  choose A hA hclique using hstar
  let head : V → Prop := fun u =>
    (⟨u,rfl⟩ : G.connectedComponentMk u) ∈ A (G.connectedComponentMk u)
  let leaf : V → Option V := fun u =>
    (starLeafLabel (G.connectedComponentMk u).toSimpleGraph
      (A (G.connectedComponentMk u)) ⟨u,rfl⟩).map Subtype.val
  have head_component (C : G.ConnectedComponent) (u : V) (hu : u ∈ C.supp) :
      head u ↔ (⟨u,hu⟩ : C) ∈ A C := by
    change G.connectedComponentMk u = C at hu
    subst C
    rfl
  have leaf_component (C : G.ConnectedComponent) (u : V) (hu : u ∈ C.supp) :
      leaf u = (starLeafLabel C.toSimpleGraph (A C) ⟨u,hu⟩).map Subtype.val := by
    change G.connectedComponentMk u = C at hu
    subst C
    rfl
  have component_form (C : G.ConnectedComponent) (u v : V)
      (hu : u ∈ C.supp) (hv : v ∈ C.supp) :
      G.Adj u v ↔ u ≠ v ∧ (head u ∨ head v ∨ leaf u = leaf v) := by
    have hleaf : leaf u = leaf v ↔
        starLeafLabel C.toSimpleGraph (A C) ⟨u,hu⟩ =
          starLeafLabel C.toSimpleGraph (A C) ⟨v,hv⟩ := by
      rw [leaf_component C u hu,leaf_component C v hv]
      exact (Option.map_injective Subtype.val_injective).eq_iff
    have h := star_leaf_form C.toSimpleGraph (A C) (hA C) (hclique C)
      ⟨u,hu⟩ ⟨v,hv⟩
    simpa only [head_component C u hu,head_component C v hv,hleaf,
      ne_eq,Subtype.mk.injEq,C.toSimpleGraph_adj hu hv] using h
  refine ⟨head,leaf,?_⟩
  intro u v
  constructor
  · intro huv
    have hc := ConnectedComponent.sound huv.reachable
    exact ⟨huv.ne,hc,
      ((component_form (G.connectedComponentMk u) u v rfl hc.symm).mp huv).2⟩
  · rintro ⟨hne,hc,hhead⟩
    exact (component_form (G.connectedComponentMk u) u v rfl hc.symm).mpr ⟨hne,hhead⟩

/-- A finite saturated graph without a connected s-matching has the exact
head-and-tail adjacency form needed by the completion argument. -/
theorem maximal_no_connected_matching_representation
    {V : Type*} [Fintype V] (G : SimpleGraph V) (s : ℕ)
    (hno : ¬ HasCM G s)
    (hmax : ∀ H : SimpleGraph V, G ≤ H → ¬ HasCM H s → H = G) :
    ∃ head : V → Prop, ∃ leaf : V → Option V,
      ∀ u v, G.Adj u v ↔ u ≠ v ∧ G.connectedComponentMk u = G.connectedComponentMk v ∧
        (head u ∨ head v ∨ leaf u = leaf v) :=
  component_star_representation G (component_matching_star G s hno hmax)

end MatchingStability

#print axioms MatchingStability.component_star_representation
#print axioms MatchingStability.maximal_no_connected_matching_representation
