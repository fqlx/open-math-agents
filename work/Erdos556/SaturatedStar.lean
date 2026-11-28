import EssentialVertex

/-!
The star structure of a maximal graph without a perfect matching, derived
directly from Mathlib's proved Tutte theorem.  This is the saturation step used
after adjoining universal vertices in connected-matching stability arguments.
Credit: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

theorem odd_components_ncard_eq_of_reachable_eq
    {V : Type*} {G H : SimpleGraph V} (h : G.Reachable = H.Reachable) :
    G.oddComponents.ncard = H.oddComponents.ncard := by
  change
    ({c : Quot G.Reachable | Odd ({v : V | Quot.mk G.Reachable v = c} : Set V).ncard} :
      Set (Quot G.Reachable)).ncard =
    ({c : Quot H.Reachable | Odd ({v : V | Quot.mk H.Reachable v = c} : Set V).ncard} :
      Set (Quot H.Reachable)).ncard
  rw [h]

theorem reachable_eq_of_adj_reachable
    {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H)
    (hadj : ∀ x y, H.Adj x y → G.Reachable x y) :
    G.Reachable = H.Reachable := by
  ext x y
  constructor
  · exact fun h => h.mono hle
  · rintro ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons u v w huv p ih => exact (hadj u v huv).trans ih

set_option backward.isDefEq.respectTransparency false in
theorem tutte_violator_deleted_not_preconnected
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (heven : Even (Fintype.card V)) (S : Set V) (hS : G.IsTutteViolator S) :
    ¬((⊤ : G.Subgraph).deleteVerts S).coe.Preconnected := by
  classical
  intro hK
  let K := ((⊤ : G.Subgraph).deleteVerts S).coe
  have hle := odd_components_le_one_of_preconnected K hK
  have hlt : S.ncard < K.oddComponents.ncard := hS
  have hs0 : S.ncard = 0 := by omega
  have hsEmpty : S = ∅ := (Set.ncard_eq_zero (s := S) (Set.toFinite S)).mp hs0
  have hcardK : Nat.card ((⊤ : G.Subgraph).deleteVerts S).verts = Fintype.card V := by
    rw [hsEmpty, Subgraph.deleteVerts_empty]
    simp [Nat.card_eq_fintype_card]
  have hodd : Odd K.oddComponents.ncard := by
    have hc : K.oddComponents.ncard = 1 := by omega
    simp [hc]
  have := (odd_ncard_oddComponents K).mp hodd
  exact (Nat.not_odd_iff_even.mpr heven) (hcardK ▸ this)

set_option backward.isDefEq.respectTransparency false in
theorem universal_vertices_subset_tutte_violator
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (heven : Even (Fintype.card V)) (S : Set V) (hS : G.IsTutteViolator S) :
    G.universalVerts ⊆ S := by
  intro v hv
  by_contra hvS
  let K := ((⊤ : G.Subgraph).deleteVerts S).coe
  let u : ((⊤ : G.Subgraph).deleteVerts S).verts := ⟨v, by exact ⟨by trivial, hvS⟩⟩
  have hu : K.IsUniversal u := by
    intro w huw
    exact Subgraph.deleteVerts_adj.mpr ⟨by trivial, hvS, by trivial, w.property.2,
      hv (fun h => huw (Subtype.ext h))⟩
  apply tutte_violator_deleted_not_preconnected G heven S hS
  intro x y
  exact (SimpleGraph.Reachable.of_isUniversal x hu).symm.trans
    (SimpleGraph.Reachable.of_isUniversal y hu)

set_option backward.isDefEq.respectTransparency false in
theorem maximal_perfect_matching_free_star
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hfree : G.IsMatchingFree)
    (hmax : ∀ H : SimpleGraph V, G < H → ∃ M : H.Subgraph, M.IsPerfectMatching) :
    ∃ S : Set V, G.IsTutteViolator S ∧ S ⊆ G.universalVerts ∧
      ∀ C : ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent,
        ((⊤ : G.Subgraph).deleteVerts S).coe.IsClique C.supp := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, G.IsTutteViolator S := by
    by_contra! hn
    obtain ⟨M, hM⟩ := (SimpleGraph.tutte (G := G)).mpr hn
    exact hfree M hM
  let K := ((⊤ : G.Subgraph).deleteVerts S).coe
  let J : SimpleGraph V := {
    Adj := fun x y => x ≠ y ∧ (x ∈ S ∨ y ∈ S ∨
      ∃ hx : x ∉ S, ∃ hy : y ∉ S,
        K.Reachable ⟨x, ⟨by trivial, hx⟩⟩ ⟨y, ⟨by trivial, hy⟩⟩)
    symm.symm := by
      intro x y h
      refine ⟨h.1.symm, ?_⟩
      rcases h.2 with hx | hy | ⟨hx, hy, hr⟩
      · exact Or.inr (Or.inl hx)
      · exact Or.inl hy
      · exact Or.inr (Or.inr ⟨hy, hx, hr.symm⟩)
    loopless.irrefl := fun _ h => h.1 rfl }
  have hle : G ≤ J := by
    intro x y hxy
    refine ⟨hxy.ne, ?_⟩
    by_cases hx : x ∈ S
    · exact Or.inl hx
    by_cases hy : y ∈ S
    · exact Or.inr (Or.inl hy)
    exact Or.inr (Or.inr ⟨hx, hy,
      (show K.Adj ⟨x, ⟨by trivial, hx⟩⟩ ⟨y, ⟨by trivial, hy⟩⟩ from
        Subgraph.deleteVerts_adj.mpr ⟨by trivial, hx, by trivial, hy, hxy⟩).reachable⟩)
  have hreach : K.Reachable = ((⊤ : J.Subgraph).deleteVerts S).coe.Reachable := by
    apply reachable_eq_of_adj_reachable (G := K)
      (H := ((⊤ : J.Subgraph).deleteVerts S).coe)
      (Subgraph.deleteVerts_mono' (G := G) (G' := J) S hle)
    intro x y hxy
    have hJ : J.Adj x y := Subgraph.coe_adj_sub _ _ _ hxy
    rcases hJ.2 with hx | hy | ⟨hx, hy, hr⟩
    · exact (x.property.2 hx).elim
    · exact (y.property.2 hy).elim
    · exact hr
  have hJS : J.IsTutteViolator S := by
    unfold SimpleGraph.IsTutteViolator at hS ⊢
    rwa [← odd_components_ncard_eq_of_reachable_eq hreach]
  have hge : J ≤ G := by
    by_contra hn
    obtain ⟨M, hM⟩ := hmax J (lt_of_le_not_ge hle hn)
    exact SimpleGraph.not_isTutteViolator_of_isPerfectMatching hM S hJS
  refine ⟨S, hS, ?_, ?_⟩
  · intro x hx y hxy
    exact hge ⟨hxy, Or.inl hx⟩
  · intro C x hx y hy hxy
    exact Subgraph.deleteVerts_adj.mpr ⟨by trivial, x.property.2, by trivial,
      y.property.2, hge ⟨fun h => hxy (Subtype.ext h),
        Or.inr (Or.inr ⟨x.property.2, y.property.2, C.reachable_of_mem_supp hx hy⟩)⟩⟩

#print axioms odd_components_ncard_eq_of_reachable_eq
#print axioms universal_vertices_subset_tutte_violator
#print axioms maximal_perfect_matching_free_star

end MatchingStability
