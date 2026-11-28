import BipartiteConnectedMatching
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
Joining disjoint matching families through an edge between their connected
regions. Credit: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

theorem HasCM.of_two_matchings
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (M N : G.Subgraph) (hM : M.IsMatching) (hN : N.IsMatching)
    (hd : Disjoint M.verts N.verts) (s t : ℕ)
    (hsizeM : 2 * s ≤ M.verts.ncard) (hsizeN : 2 * t ≤ N.verts.ncard)
    (x y : V) (hMr : ∀ u ∈ M.verts, G.Reachable u x)
    (hNr : ∀ v ∈ N.verts, G.Reachable v y) (hxy : G.Reachable x y) :
    HasCM G (s + t) := by
  have hsup : (M ⊔ N).IsMatching := hM.sup hN (by
    simpa only [hM.support_eq_verts, hN.support_eq_verts] using hd)
  have hcard : (M ⊔ N).verts.ncard = M.verts.ncard + N.verts.ncard := by
    rw [Subgraph.verts_sup, Set.ncard_union_eq hd]
  have hr : ∀ u ∈ (M ⊔ N).verts, G.Reachable u x := by
    intro u hu
    rcases hu with hu | hu
    · exact hMr u hu
    · exact (hNr u hu).trans hxy.symm
  exact ⟨M ⊔ N, hsup, by omega, fun u hu v hv => (hr u hu).trans (hr v hv).symm⟩

theorem matching_in_complete_join
    {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (s : ℕ)
    (hd : Disjoint A B) (hA : s ≤ A.card) (hB : s ≤ B.card)
    (hjoin : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    ∃ M : G.Subgraph, M.IsMatching ∧ 2 * s ≤ M.verts.ncard ∧
      M.verts ⊆ (A : Set V) ∪ (B : Set V) ∧
      ∀ u ∈ M.verts, ∀ x ∈ (A : Set V) ∪ (B : Set V), G.Reachable u x := by
  classical
  let H := G.between (A : Set V) (B : Set V)
  obtain ⟨M₀, hM₀, hsize, _⟩ := HasCM.of_complete_join H A B s hd hA hB
    (fun a ha b hb => ⟨hjoin a ha b hb, Or.inl ⟨ha, hb⟩⟩)
  let M := M₀.map (Hom.ofLE (G.between_le (s := (A : Set V)) (t := (B : Set V))))
  have hM : M.IsMatching := hM₀.map_ofLE G.between_le
  have hMv : M.verts = M₀.verts := by simp [M, Subgraph.map_verts]
  refine ⟨M, hM, by simpa only [hMv] using hsize, ?_, ?_⟩
  · intro u hu
    rw [hMv] at hu
    obtain ⟨v, huv, _⟩ := hM₀ hu
    rcases huv.adj_sub.2 with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  · intro u hu x hx
    rw [hMv] at hu
    obtain ⟨v, huv, _⟩ := hM₀ hu
    rcases huv.adj_sub.2 with ⟨huA, hvB⟩ | ⟨huB, hvA⟩ <;>
      rcases hx with hxA | hxB
    · exact huv.adj_sub.1.reachable.trans (hjoin x hxA v hvB).symm.reachable
    · exact (hjoin u huA x hxB).reachable
    · exact (hjoin x hxA u huB).symm.reachable
    · exact huv.adj_sub.1.reachable.trans (hjoin v hvA x hxB).reachable

theorem HasCM.of_bridged_complete_joins
    {V : Type*} [Fintype V] (G : SimpleGraph V) (A B C D : Finset V) (s t : ℕ)
    (hAB : Disjoint A B) (hCD : Disjoint C D)
    (hregions : Disjoint ((A : Set V) ∪ (B : Set V)) ((C : Set V) ∪ (D : Set V)))
    (hA : s ≤ A.card) (hB : s ≤ B.card) (hC : t ≤ C.card) (hD : t ≤ D.card)
    (hjoinAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hjoinCD : ∀ c ∈ C, ∀ d ∈ D, G.Adj c d)
    (x y : V) (hx : x ∈ (A : Set V) ∪ (B : Set V))
    (hy : y ∈ (C : Set V) ∪ (D : Set V)) (hxy : G.Adj x y) :
    HasCM G (s + t) := by
  obtain ⟨M, hM, hsizeM, hsubM, hrM⟩ := matching_in_complete_join G A B s hAB hA hB hjoinAB
  obtain ⟨N, hN, hsizeN, hsubN, hrN⟩ := matching_in_complete_join G C D t hCD hC hD hjoinCD
  exact HasCM.of_two_matchings G M N hM hN (hregions.mono hsubM hsubN) s t
    hsizeM hsizeN x y (fun u hu => hrM u hu x hx) (fun v hv => hrN v hv y hy) hxy.reachable

#print axioms matching_in_complete_join
#print axioms HasCM.of_bridged_complete_joins

end MatchingStability
