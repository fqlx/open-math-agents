import EssentialVertex

/-!
Choosing an exact number of edges from a finite matching.
The erase-two-endpoints induction follows the matching-pair extraction method
in the accepted luczak_asymptotic_even.R1.H2 proof, with an arbitrary vertex
type and a closed vertex-set conclusion instead of an ordered list of edges.
Credit: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

theorem matching_closed_subset_card
    {V : Type*} {G : SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching)
    (k : ℕ) (S : Finset V)
    (hSverts : ∀ x ∈ S, x ∈ M.verts)
    (hSclosed : ∀ x ∈ S, ∀ y, M.Adj x y → y ∈ S)
    (hScard : 2 * k ≤ S.card) :
    ∃ T : Finset V, T ⊆ S ∧ T.card = 2 * k ∧
      ∀ x ∈ T, ∀ y, M.Adj x y → y ∈ T := by
  classical
  induction k generalizing S with
  | zero => exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨u, huS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨v, huvAdj, _⟩ := hM (hSverts u huS)
    have hvS : v ∈ S := hSclosed u huS v huvAdj
    have huv : u ≠ v := huvAdj.ne
    let S' := (S.erase u).erase v
    have hS'sub : S' ⊆ S := by
      intro x hx
      exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hS'closed : ∀ x ∈ S', ∀ y, M.Adj x y → y ∈ S' := by
      intro x hx y hxy
      have hxv : x ≠ v := Finset.ne_of_mem_erase hx
      have hxu : x ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
        hSclosed x (hS'sub hx) y hxy⟩⟩
      · rintro rfl
        exact hxu (hM.eq_of_adj_right hxy huvAdj)
      · rintro rfl
        exact hxv (hM.eq_of_adj_right hxy huvAdj.symm)
    have hS'card : 2 * k ≤ S'.card := by
      have hc1 := Finset.card_erase_of_mem huS
      have hc2 := Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨huv.symm, hvS⟩ : v ∈ S.erase u)
      change 2 * k ≤ ((S.erase u).erase v).card
      omega
    obtain ⟨T, hTsub, hTcard, hTclosed⟩ := ih S'
      (fun x hx => hSverts x (hS'sub hx)) hS'closed hS'card
    have huT : u ∉ T := by
      intro h
      exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (hTsub h)) rfl
    have hvT : v ∉ T := by
      intro h
      exact Finset.ne_of_mem_erase (hTsub h) rfl
    refine ⟨insert u (insert v T), ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact huS
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hvS
      · exact hS'sub (hTsub hx)
    · simp [Finset.card_insert_of_notMem, huT, hvT, huv, hTcard]
      omega
    · intro x hx y hxy
      rcases Finset.mem_insert.mp hx with rfl | hx
      · have hy : y = v := hM.eq_of_adj_left hxy huvAdj
        simp [hy]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · have hy : y = u := hM.eq_of_adj_left hxy huvAdj.symm
        simp [hy]
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hTclosed x hx y hxy))

theorem exists_submatching_card
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M : G.Subgraph) (hM : M.IsMatching) (k : ℕ) (hk : 2 * k ≤ M.verts.ncard) :
    ∃ N : G.Subgraph, N ≤ M ∧ N.IsMatching ∧ N.verts.ncard = 2 * k := by
  classical
  obtain ⟨T, hTsub, hTcard, hTclosed⟩ := matching_closed_subset_card M hM k
    M.verts.toFinset (by simp) (by
      intro x hx y hxy
      simpa using hxy.snd_mem)
    (by simpa only [Set.ncard_eq_toFinset_card'] using hk)
  let N := M.induce (T : Set V)
  have hsub : N ≤ M := by
    constructor
    · intro x hx
      exact Set.mem_toFinset.mp (hTsub hx)
    · intro x y h
      exact h.2.2
  have hN : N.IsMatching := by
    intro x hx
    obtain ⟨y, hxy, huniq⟩ := hM (hsub.1 hx)
    refine ⟨y, ⟨hx, hTclosed x hx y hxy, hxy⟩, ?_⟩
    intro z hz
    exact huniq z hz.2.2
  refine ⟨N, hsub, hN, ?_⟩
  simpa [N] using hTcard

#print axioms exists_submatching_card

end MatchingStability
