import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic

/-!
Common connected-matching interface and finite saturation existence.
Credit: @fqlx. The matching-size convention counts edges: a size-s matching
covers at least 2s vertices in one connected component.
-/

open SimpleGraph Set

namespace MatchingStability

def HasCM {V : Type*} (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∃ M : G.Subgraph, M.IsMatching ∧ 2*s ≤ M.verts.ncard ∧
    ∀ u∈M.verts, ∀ v∈M.verts, G.Reachable u v

theorem HasCM.map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {s : ℕ} (h : HasCM G s) (f : G →g H) (hf : Function.Injective f) : HasCM H s := by
  obtain ⟨M,hM,hsize,hcon⟩ := h
  refine ⟨M.map f,hM.map f hf,?_,?_⟩
  · simpa only [Subgraph.map_verts,Set.ncard_image_of_injective M.verts hf] using hsize
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    exact (hcon u hu v hv).map f

theorem HasCM.mono {V : Type*} {G H : SimpleGraph V} {s : ℕ}
    (h : HasCM G s) (hle : G≤H) : HasCM H s :=
  h.map (Hom.ofLE hle) Function.injective_id

theorem HasCM.of_preconnected {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (hG : G.Preconnected) (M : G.Subgraph) (hM : M.IsMatching)
    (hsize : 2*s≤M.verts.ncard) : HasCM G s :=
  ⟨M,hM,hsize,fun u _ v _ => hG u v⟩

theorem not_hasCM_iff_of_preconnected {V : Type*} {G : SimpleGraph V} (s : ℕ)
    (hG : G.Preconnected) :
    ¬ HasCM G s ↔ ∀ M : G.Subgraph, M.IsMatching → M.verts.ncard < 2*s := by
  constructor
  · intro h M hM
    by_contra hsize
    exact h (HasCM.of_preconnected hG M hM (by omega))
  · rintro h ⟨M,hM,hsize,_⟩
    exact (Nat.not_lt_of_ge hsize) (h M hM)

theorem component_matching_bound {V : Type*} {G : SimpleGraph V} (s : ℕ)
    (h : ¬ HasCM G s) (C : G.ConnectedComponent)
    (M : C.toSimpleGraph.Subgraph) (hM : M.IsMatching) : M.verts.ncard < 2*s := by
  by_contra hsize
  have hC : HasCM C.toSimpleGraph s :=
    HasCM.of_preconnected C.connected_toSimpleGraph.preconnected M hM (by omega)
  exact h (hC.map C.toSimpleGraph_hom Subtype.val_injective)

/-- Every finite multicolouring with no connected s-matching extends to one
maximal with that property. Edges may carry more than one colour. -/
theorem exists_maximal_multicolouring {V : Type*} [Finite V]
    (c : Fin 3 → SimpleGraph V) (s : ℕ) (hno : ∀ k, ¬ HasCM (c k) s) :
    ∃ C : Fin 3 → SimpleGraph V,
      c≤C ∧ (∀ k, ¬ HasCM (C k) s) ∧
      ∀ D : Fin 3 → SimpleGraph V, C≤D → (∀ k, ¬ HasCM (D k) s) → D=C := by
  obtain ⟨C,hcC,hC⟩ := Finite.exists_le_maximal
    (p:=fun C : Fin 3 → SimpleGraph V => ∀ k, ¬ HasCM (C k) s) hno
  exact ⟨C,hcC,hC.1,fun D hCD hD => le_antisymm (hC.2 hD hCD) hCD⟩

end MatchingStability

#print axioms MatchingStability.HasCM.map
#print axioms MatchingStability.component_matching_bound
#print axioms MatchingStability.exists_maximal_multicolouring
