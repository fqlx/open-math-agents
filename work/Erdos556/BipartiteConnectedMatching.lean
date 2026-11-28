import FiniteMatchingCover
import ConnectedMatchingSupport

/-!
Connected matching constructions used in the exact two-color bipartite
classification. Credit: @fqlx.
-/

open SimpleGraph

namespace MatchingStability

theorem HasCM.of_complete_join
    {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (s : ℕ)
    (hd : Disjoint A B) (hA : s ≤ A.card) (hB : s ≤ B.card)
    (hjoin : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) : HasCM G s := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : Fin s ↪ V, Set.range f ⊆ A :=
    Function.Embedding.exists_of_card_le_finset (by simpa using hA)
  obtain ⟨g, hg⟩ : ∃ g : Fin s ↪ V, Set.range g ⊆ B :=
    Function.Embedding.exists_of_card_le_finset (by simpa using hB)
  have hfA : ∀ i, f i ∈ A := fun i => hf ⟨i, rfl⟩
  have hgB : ∀ i, g i ∈ B := fun i => hg ⟨i, rfl⟩
  have hdisj : ∀ i j, f i ≠ g j := by
    intro i j h
    exact Finset.disjoint_left.mp hd (hfA i) (h.symm ▸ hgB j)
  obtain ⟨M, hM, hMv, hc⟩ := matching_of_injective_endpoints G f g
    f.injective g.injective hdisj (fun i => hjoin (f i) (hfA i) (g i) (hgB i))
  refine ⟨M, hM, by simpa using hc.ge, ?_⟩
  intro u hu v hv
  rw [hMv] at hu hv
  rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases hv with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact (hjoin (f i) (hfA i) (g i) (hgB i)).reachable.trans
      (hjoin (f j) (hfA j) (g i) (hgB i)).symm.reachable
  · exact (hjoin (f i) (hfA i) (g j) (hgB j)).reachable
  · exact (hjoin (f j) (hfA j) (g i) (hgB i)).symm.reachable
  · exact (hjoin (f i) (hfA i) (g i) (hgB i)).symm.reachable.trans
      (hjoin (f i) (hfA i) (g j) (hgB j)).reachable

theorem matching_bound_of_edges_in_one_component
    {V : Type*} {G : SimpleGraph V} (s : ℕ) (hno : ¬ HasCM G s)
    (C : G.ConnectedComponent) (hC : ∀ u v, G.Adj u v → u ∈ C.supp) :
    ∀ M : G.Subgraph, M.IsMatching → M.verts.ncard < 2 * s := by
  intro M hM
  by_contra! hbig
  apply hno
  refine ⟨M, hM, hbig, ?_⟩
  intro u hu v hv
  obtain ⟨u', huu', _⟩ := hM hu
  obtain ⟨v', hvv', _⟩ := hM hv
  exact C.reachable_of_mem_supp (hC u u' huu'.adj_sub) (hC v v' hvv'.adj_sub)

theorem HasCM.of_complete_join_and_extra_edge
    {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (s : ℕ)
    (hd : Disjoint A B) (hA : s ≤ A.card) (hB : s + 1 ≤ B.card)
    (hjoin : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (x y : V) (hxA : x ∉ A) (hxB : x ∉ B) (hyB : y ∈ B)
    (hxy : G.Adj x y) : HasCM G (s + 1) := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : Fin s ↪ V, Set.range f ⊆ A :=
    Function.Embedding.exists_of_card_le_finset (by simpa using hA)
  have hBerase : s ≤ (B.erase y).card := by
    rw [Finset.card_erase_of_mem hyB]
    omega
  obtain ⟨g, hg⟩ : ∃ g : Fin s ↪ V, Set.range g ⊆ B.erase y :=
    Function.Embedding.exists_of_card_le_finset (by simpa using hBerase)
  have hfA : ∀ i, f i ∈ A := fun i => hf ⟨i, rfl⟩
  have hgB : ∀ i, g i ∈ B := fun i => Finset.mem_of_mem_erase (hg ⟨i, rfl⟩)
  have hgNe : ∀ i, g i ≠ y := fun i => Finset.ne_of_mem_erase (hg ⟨i, rfl⟩)
  let left : Option (Fin s) → V
    | none => x
    | some i => f i
  let right : Option (Fin s) → V
    | none => y
    | some i => g i
  have hleft : Function.Injective left := by
    intro i j h
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j =>
        have hh : x = f j := h
        exact (hxA (hh.symm ▸ hfA j)).elim
    | some i =>
      cases j with
      | none =>
        have hh : f i = x := h
        exact (hxA (hh ▸ hfA i)).elim
      | some j => exact congrArg some (f.injective h)
  have hright : Function.Injective right := by
    intro i j h
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact (hgNe j (show y = g j from h).symm).elim
    | some i =>
      cases j with
      | none => exact (hgNe i h).elim
      | some j => exact congrArg some (g.injective h)
  have hrightB : ∀ i, right i ∈ B := by
    intro i
    cases i with
    | none => exact hyB
    | some i => exact hgB i
  have hdisj : ∀ i j, left i ≠ right j := by
    intro i j h
    have hmem : left i ∈ B := h.symm ▸ hrightB j
    cases i with
    | none => exact hxB hmem
    | some i => exact Finset.disjoint_left.mp hd (hfA i) hmem
  have hedges : ∀ i, G.Adj (left i) (right i) := by
    intro i
    cases i with
    | none => exact hxy
    | some i => exact hjoin (f i) (hfA i) (g i) (hgB i)
  obtain ⟨M, hM, hMv, hc⟩ := matching_of_injective_endpoints G left right
    hleft hright hdisj hedges
  have hleftReach : ∀ i, G.Reachable (left i) y := by
    intro i
    cases i with
    | none => exact hxy.reachable
    | some i => exact (hjoin (f i) (hfA i) y hyB).reachable
  have hrightReach : ∀ i, G.Reachable (right i) y := by
    intro i
    cases i with
    | none => exact SimpleGraph.Reachable.rfl
    | some i =>
      exact (hjoin (f i) (hfA i) (g i) (hgB i)).symm.reachable.trans
        (hjoin (f i) (hfA i) y hyB).reachable
  have hreach : ∀ u ∈ M.verts, G.Reachable u y := by
    intro u hu
    rw [hMv] at hu
    rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hleftReach i
    · exact hrightReach i
  refine ⟨M, hM, ?_, fun u hu v hv => (hreach u hu).trans (hreach v hv).symm⟩
  simpa using hc.ge

#print axioms HasCM.of_complete_join
#print axioms matching_bound_of_edges_in_one_component
#print axioms HasCM.of_complete_join_and_extra_edge

end MatchingStability
