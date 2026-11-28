import ConnectedMatchingBridges

/-!
Quantitative cleaning of a red/blue strip into a clique of the third colour.
This is the finite matching argument in Section 4 of
`finite_matching_stability_blueprint.md`, based on Letzter's connected-matching
method. The constants count deleted vertices, not matching edges.
Credit: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

/-- An internal matching can be extended through a complete join, with every
matching edge in the same connected component. -/
theorem HasCM.of_internal_matching_and_join
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X W : Finset V) (s : ℕ)
    (hdis : Disjoint X W) (hX : X.Nonempty) (hXs : X.card ≤ s)
    (hcapacity : 2 * s ≤ W.card + X.card)
    (hjoin : ∀ x ∈ X, ∀ w ∈ W, G.Adj x w)
    (M : G.Subgraph) (hM : M.IsMatching)
    (hMW : M.verts ⊆ (W : Set V))
    (hsize : 2 * (s - X.card) ≤ M.verts.ncard) :
    HasCM G s := by
  classical
  obtain ⟨N, hNM, hN, hNsize⟩ := exists_submatching_card M hM (s - X.card) hsize
  have hNW : N.verts ⊆ (W : Set V) := hNM.1.trans hMW
  have hNfin : N.verts.toFinset ⊆ W := by
    intro x hx
    exact hNW (Set.mem_toFinset.mp hx)
  have hNcard : N.verts.toFinset.card = 2 * (s - X.card) := by
    simpa only [← Set.ncard_eq_toFinset_card'] using hNsize
  let B := W \ N.verts.toFinset
  have hBcard : X.card ≤ B.card := by
    have hc : B.card = W.card - N.verts.toFinset.card :=
      Finset.card_sdiff_of_subset hNfin
    omega
  have hXB : Disjoint X B := hdis.mono_right Finset.sdiff_subset
  obtain ⟨J, hJ, hJsize, hJsub, hJreach⟩ :=
    matching_in_complete_join G X B X.card hXB le_rfl hBcard
      (fun x hx w hw => hjoin x hx w ((Finset.mem_sdiff.mp hw).1))
  have hNJ : Disjoint N.verts J.verts := by
    rw [Set.disjoint_left]
    intro u huN huJ
    rcases hJsub huJ with huX | huB
    · exact Finset.disjoint_left.mp hdis huX (hNW huN)
    · exact (Finset.mem_sdiff.mp huB).2 (Set.mem_toFinset.mpr huN)
  obtain ⟨x, hx⟩ := hX
  have hCM := HasCM.of_two_matchings G N J hN hJ hNJ (s - X.card) X.card
    (le_of_eq hNsize.symm) hJsize x x
    (fun u hu => (hjoin x hx u (hNW hu)).symm.reachable)
    (fun u hu => hJreach u hu x (Or.inl hx)) SimpleGraph.Reachable.rfl
  simpa only [Nat.sub_add_cancel hXs] using hCM

/-- Endpoints of a maximal matching cover every edge. If no matching has
`ell` edges, this uses at most `2 * (ell - 1)` vertices. -/
theorem exists_small_cover_of_internal_matching_bound
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (W : Finset V) (ell : ℕ) (hell : 1 ≤ ell)
    (hbound : ∀ M : G.Subgraph, M.IsMatching →
      M.verts ⊆ (W : Set V) → M.verts.ncard < 2 * ell) :
    ∃ D : Finset V, D ⊆ W ∧ D.card ≤ 2 * (ell - 1) ∧
      ∀ u ∈ W, ∀ v ∈ W, G.Adj u v → u ∈ D ∨ v ∈ D := by
  classical
  have hbot : (⊥ : G.Subgraph).IsMatching ∧
      (⊥ : G.Subgraph).verts ⊆ (W : Set V) := by
    constructor
    · intro v hv
      exact hv.elim
    · exact Set.empty_subset _
  obtain ⟨M, _, hmax⟩ := Finite.exists_le_maximal
    (p := fun M : G.Subgraph => M.IsMatching ∧ M.verts ⊆ (W : Set V)) hbot
  have hM := hmax.1.1
  have hMW := hmax.1.2
  refine ⟨M.verts.toFinset, ?_, ?_, ?_⟩
  · intro x hx
    exact hMW (Set.mem_toFinset.mp hx)
  · have hlt := hbound M hM hMW
    rw [Set.ncard_eq_toFinset_card'] at hlt
    obtain ⟨k, hk⟩ := hM.even_card
    omega
  · intro u hu v hv huv
    by_contra hn
    push Not at hn
    have huM : u ∉ M.verts := by simpa using hn.1
    have hvM : v ∉ M.verts := by simpa using hn.2
    let E := G.subgraphOfAdj huv
    have hE : E.IsMatching := Subgraph.IsMatching.subgraphOfAdj huv
    have hEM : Disjoint M.verts E.verts := by
      rw [Set.disjoint_left]
      intro z hzM hzE
      have hz : z = u ∨ z = v := by simpa [E, subgraphOfAdj_verts] using hzE
      rcases hz with rfl | rfl
      · exact huM hzM
      · exact hvM hzM
    have hsup : (M ⊔ E).IsMatching := hM.sup hE (by
      simpa only [hM.support_eq_verts, hE.support_eq_verts] using hEM)
    have hsupW : (M ⊔ E).verts ⊆ (W : Set V) := by
      intro z hz
      rcases hz with hzM | hzE
      · exact hMW hzM
      · have hz : z = u ∨ z = v := by simpa [E, subgraphOfAdj_verts] using hzE
        rcases hz with rfl | rfl
        · exact hu
        · exact hv
    have hle : M ⊔ E ≤ M := hmax.2 ⟨hsup, hsupW⟩ le_sup_left
    apply huM
    exact hle.1 (Or.inr (by simp [E, subgraphOfAdj_verts]))

/-- Removing the endpoints of two small internal matchings leaves a clique
in the third colour. The two endpoint sets are chosen independently. -/
theorem strip_clique_cleanup
    {V : Type*} [Fintype V] (R B G : SimpleGraph V)
    (X Y W : Finset V) (s : ℕ)
    (hXW : Disjoint X W) (hYW : Disjoint Y W)
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (hXs : X.card < s) (hYs : Y.card < s)
    (hcapX : 2 * s ≤ W.card + X.card)
    (hcapY : 2 * s ≤ W.card + Y.card)
    (hred : ∀ x ∈ X, ∀ w ∈ W, R.Adj x w)
    (hblue : ∀ y ∈ Y, ∀ w ∈ W, B.Adj y w)
    (hcover : ∀ u ∈ W, ∀ v ∈ W, u ≠ v →
      R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hnoR : ¬ HasCM R s) (hnoB : ¬ HasCM B s) :
    ∃ W' : Finset V, W' ⊆ W ∧
      W.card ≤ W'.card + 2 * (s - X.card - 1) + 2 * (s - Y.card - 1) ∧
      G.IsClique (W' : Set V) := by
  classical
  have hRbound : ∀ M : R.Subgraph, M.IsMatching →
      M.verts ⊆ (W : Set V) → M.verts.ncard < 2 * (s - X.card) := by
    intro M hM hMW
    by_contra hn
    exact hnoR (HasCM.of_internal_matching_and_join R X W s hXW hX hXs.le
      hcapX hred M hM hMW (by omega))
  have hBbound : ∀ M : B.Subgraph, M.IsMatching →
      M.verts ⊆ (W : Set V) → M.verts.ncard < 2 * (s - Y.card) := by
    intro M hM hMW
    by_contra hn
    exact hnoB (HasCM.of_internal_matching_and_join B Y W s hYW hY hYs.le
      hcapY hblue M hM hMW (by omega))
  obtain ⟨D_R, hDRW, hDRcard, hDRcover⟩ :=
    exists_small_cover_of_internal_matching_bound R W (s - X.card) (by omega) hRbound
  obtain ⟨D_B, hDBW, hDBcard, hDBcover⟩ :=
    exists_small_cover_of_internal_matching_bound B W (s - Y.card) (by omega) hBbound
  let W' := W \ (D_R ∪ D_B)
  refine ⟨W', Finset.sdiff_subset, ?_, ?_⟩
  · have hDW : D_R ∪ D_B ⊆ W := Finset.union_subset hDRW hDBW
    have hc : W'.card = W.card - (D_R ∪ D_B).card :=
      Finset.card_sdiff_of_subset hDW
    have hu := Finset.card_union_le D_R D_B
    have hl := Finset.card_le_card hDW
    omega
  · intro u hu v hv huv
    have huW : u ∈ W := (Finset.mem_sdiff.mp hu).1
    have hvW : v ∈ W := (Finset.mem_sdiff.mp hv).1
    have huD : u ∉ D_R ∪ D_B := (Finset.mem_sdiff.mp hu).2
    have hvD : v ∉ D_R ∪ D_B := (Finset.mem_sdiff.mp hv).2
    rcases hcover u huW v hvW huv with hr | hb | hg
    · rcases hDRcover u huW v hvW hr with hur | hvr
      · exact (huD (Finset.mem_union_left _ hur)).elim
      · exact (hvD (Finset.mem_union_left _ hvr)).elim
    · rcases hDBcover u huW v hvW hb with hub | hvb
      · exact (huD (Finset.mem_union_right _ hub)).elim
      · exact (hvD (Finset.mem_union_right _ hvb)).elim
    · exact hg

#print axioms HasCM.of_internal_matching_and_join
#print axioms exists_small_cover_of_internal_matching_bound
#print axioms strip_clique_cleanup

end MatchingStability
