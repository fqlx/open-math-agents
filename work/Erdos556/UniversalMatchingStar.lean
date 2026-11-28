import MatchingTrimming
import SaturatedStar

/-!
Universal-vertex extensions convert the absence of a fixed-size ordinary
matching into the absence of a perfect matching.  Pulling back the saturated
perfect-matching-free star structure then gives the corresponding ordinary
matching theorem.  All finite graph facts used here are proved in Mathlib or
the imported scratch modules.  Credit: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

theorem universal_extension_adj_original
    {V W : Type*} (G : SimpleGraph V) (x y : V) :
    ((Gᶜ ⊕g (⊥ : SimpleGraph W))ᶜ).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x y := by
  by_cases hxy : G.Adj x y
  · simp [hxy, hxy.ne]
  · simp [hxy]

theorem universal_extension_perfect_matching_iff
    {V : Type*} [Fintype V] (G : SimpleGraph V) (k q : ℕ)
    (hcard : Fintype.card V = 2 * k + q) :
    (∃ P : ((Gᶜ ⊕g (⊥ : SimpleGraph (Fin q)))ᶜ).Subgraph, P.IsPerfectMatching) ↔
    ∃ M : G.Subgraph, M.IsMatching ∧ 2 * k ≤ M.verts.ncard := by
  classical
  let H := (Gᶜ ⊕g (⊥ : SimpleGraph (Fin q)))ᶜ
  let f : G ↪g H := {
    toFun := Sum.inl
    inj' := Sum.inl_injective
    map_rel_iff' := universal_extension_adj_original G _ _ }
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨M, hM, hcompl⟩ := matching_restriction_of_perfect_matching f P hP
    change M.vertsᶜ.ncard ≤ (Set.range (Sum.inl : V → V ⊕ Fin q))ᶜ.ncard at hcompl
    have hc : M.vertsᶜ.ncard ≤ q := by
      simpa only [Set.compl_range_inl, Set.ncard_range_of_injective Sum.inr_injective,
        Nat.card_eq_fintype_card, Fintype.card_fin] using hcompl
    have hsum := Set.ncard_add_ncard_compl M.verts
    simp only [Nat.card_eq_fintype_card] at hsum
    exact ⟨M, hM, by omega⟩
  · rintro ⟨M, hM, hbig⟩
    obtain ⟨M₀, _, hM₀, hM₀card⟩ := exists_submatching_card M hM k hbig
    let N := M₀.map f.toHom
    have hN : N.IsMatching := hM₀.map f.toHom f.injective
    have hNv : N.verts = Sum.inl '' M₀.verts := rfl
    let U : Set (V ⊕ Fin q) := Sum.inl '' M₀.vertsᶜ
    let W : Set (V ⊕ Fin q) := Set.range Sum.inr
    have hd : Disjoint U W := by
      rw [Set.disjoint_left]
      rintro x ⟨u, _, rfl⟩ ⟨w, hw⟩
      cases hw
    have hcover : U ∪ W = N.vertsᶜ := by
      rw [hNv]
      ext x
      cases x <;> simp [U, W]
    have hUcard : U.ncard = q := by
      rw [Set.ncard_image_of_injective _ Sum.inl_injective]
      have hsum := Set.ncard_add_ncard_compl M₀.verts
      simp only [Nat.card_eq_fintype_card] at hsum
      omega
    have hWcard : W.ncard = q := by
      rw [Set.ncard_range_of_injective Sum.inr_injective]
      simp
    apply perfect_matching_of_complete_unmatched_join H N hN U W hd hcover
      (hUcard.trans hWcard.symm)
    rintro x ⟨u, _, rfl⟩ y ⟨w, rfl⟩
    simp [H]

set_option backward.isDefEq.respectTransparency false in
theorem star_structure_comap_embedding
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (S : Set W) (hS : S ⊆ H.universalVerts)
    (hclique : ∀ C : ((⊤ : H.Subgraph).deleteVerts S).coe.ConnectedComponent,
      ((⊤ : H.Subgraph).deleteVerts S).coe.IsClique C.supp) :
    f ⁻¹' S ⊆ G.universalVerts ∧
      ∀ C : ((⊤ : G.Subgraph).deleteVerts (f ⁻¹' S)).coe.ConnectedComponent,
        ((⊤ : G.Subgraph).deleteVerts (f ⁻¹' S)).coe.IsClique C.supp := by
  let A := f ⁻¹' S
  let K := ((⊤ : G.Subgraph).deleteVerts A).coe
  let L := ((⊤ : H.Subgraph).deleteVerts S).coe
  let e : K ↪g L := {
    toFun := fun x => ⟨f x, by exact ⟨by trivial, x.property.2⟩⟩
    inj' := by
      intro x y h
      exact Subtype.ext (f.injective (congrArg Subtype.val h))
    map_rel_iff' := by
      intro x y
      constructor
      · intro h
        exact Subgraph.deleteVerts_adj.mpr ⟨by trivial, x.property.2, by trivial,
          y.property.2, f.map_adj_iff.mp (Subgraph.coe_adj_sub _ _ _ h)⟩
      · intro h
        exact Subgraph.deleteVerts_adj.mpr ⟨by trivial, x.property.2, by trivial,
          y.property.2, f.map_adj_iff.mpr (Subgraph.coe_adj_sub _ _ _ h)⟩ }
  constructor
  · intro x hx y hxy
    exact f.map_adj_iff.mp (hS hx (f.injective.ne hxy))
  · intro C x hx y hy hxy
    have hr := (C.reachable_of_mem_supp hx hy).map e.toHom
    let D := L.connectedComponentMk (e x)
    have hxD : e x ∈ D.supp := rfl
    have hyD : e y ∈ D.supp := ConnectedComponent.sound hr.symm
    exact e.map_adj_iff.mp (hclique D hxD hyD (e.injective.ne hxy))

set_option backward.isDefEq.respectTransparency false in
theorem maximal_matching_free_star
    {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hsize : 2 * k ≤ Fintype.card V)
    (hfree : ∀ M : G.Subgraph, M.IsMatching → M.verts.ncard < 2 * k)
    (hmax : ∀ F : SimpleGraph V, G < F →
      ∃ M : F.Subgraph, M.IsMatching ∧ 2 * k ≤ M.verts.ncard) :
    ∃ A : Set V, A ⊆ G.universalVerts ∧
      ∀ C : ((⊤ : G.Subgraph).deleteVerts A).coe.ConnectedComponent,
        ((⊤ : G.Subgraph).deleteVerts A).coe.IsClique C.supp := by
  classical
  let q := Fintype.card V - 2 * k
  have hcard : Fintype.card V = 2 * k + q := by omega
  let H := (Gᶜ ⊕g (⊥ : SimpleGraph (Fin q)))ᶜ
  have hHfree : H.IsMatchingFree := by
    intro P hP
    obtain ⟨M, hM, hbig⟩ := (universal_extension_perfect_matching_iff G k q hcard).mp ⟨P, hP⟩
    exact (hfree M hM).not_ge hbig
  obtain ⟨J, hHJ, hJfree, hJmax⟩ := SimpleGraph.exists_maximal_isMatchingFree hHfree
  let F := J.comap (Sum.inl : V → V ⊕ Fin q)
  have hGF : G ≤ F := by
    intro x y hxy
    exact hHJ ((universal_extension_adj_original G x y).mpr hxy)
  have hFJ : ((Fᶜ ⊕g (⊥ : SimpleGraph (Fin q)))ᶜ) ≤ J := by
    intro x y hxy
    cases x with
    | inl x =>
      cases y with
      | inl y => exact (universal_extension_adj_original F x y).mp hxy
      | inr y => exact hHJ (by simp [H])
    | inr x =>
      cases y with
      | inl y => exact hHJ (by simp [H])
      | inr y => exact hHJ (by simpa [H] using hxy.ne)
  have hFfree : ∀ M : F.Subgraph, M.IsMatching → M.verts.ncard < 2 * k := by
    intro M hM
    by_contra! hbig
    obtain ⟨P, hP⟩ := (universal_extension_perfect_matching_iff F k q hcard).mpr ⟨M, hM, hbig⟩
    exact hJfree.mono hFJ P hP
  have hFG : F ≤ G := by
    by_contra hn
    obtain ⟨M, hM, hbig⟩ := hmax F (lt_of_le_not_ge hGF hn)
    exact (hFfree M hM).not_ge hbig
  let f : G ↪g J := {
    toFun := Sum.inl
    inj' := Sum.inl_injective
    map_rel_iff' := by
      intro x y
      exact ⟨fun h => hFG h, fun h => hGF h⟩ }
  obtain ⟨S, _, hS, hclique⟩ := maximal_perfect_matching_free_star J hJfree hJmax
  exact ⟨f ⁻¹' S, star_structure_comap_embedding f S hS hclique⟩

#print axioms universal_extension_perfect_matching_iff
#print axioms star_structure_comap_embedding
#print axioms maximal_matching_free_star

end MatchingStability
