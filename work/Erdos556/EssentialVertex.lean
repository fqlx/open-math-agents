import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Tactic

/-!
Finite matching prerequisites for the connected-matching stability argument.

The essential-vertex argument uses the existing proved Tutte theorem.  It is
independent of all Erdős problem declarations and uses no additional axioms.
Credit: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

theorem perfect_matching_of_complete_unmatched_join
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (M : G.Subgraph) (hM : M.IsMatching)
    (U W : Set V) (hd : Disjoint U W)
    (hcover : U ∪ W = M.vertsᶜ) (hcard : U.ncard = W.ncard)
    (hjoin : ∀ u ∈ U, ∀ w ∈ W, G.Adj u w) :
    ∃ P : G.Subgraph, P.IsPerfectMatching := by
  classical
  let f : U ≃ W := Fintype.equivOfCardEq (by
    simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using hcard)
  obtain ⟨N, hNv, hN⟩ := Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv
    (G := G) hd f (fun u => hjoin u u.property (f u) (f u).property)
  refine ⟨M ⊔ N, hM.sup hN ?_, ?_⟩
  · rw [hM.support_eq_verts, hN.support_eq_verts, hNv, hcover]
    exact disjoint_compl_right
  · rw [Subgraph.isSpanning_iff, Subgraph.verts_sup, hNv, hcover]
    exact M.verts.union_compl_self

theorem matching_restriction_of_perfect_matching
    {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (M : H.Subgraph) (hM : M.IsPerfectMatching) :
    ∃ N : G.Subgraph, N.IsMatching ∧
      N.vertsᶜ.ncard ≤ (Set.range f)ᶜ.ncard := by
  classical
  let N : G.Subgraph := {
    verts := {v | ∃ w, M.Adj (f v) (f w)}
    Adj := fun v w => M.Adj (f v) (f w)
    adj_sub := fun h => f.map_adj_iff.mp (M.adj_sub h)
    edge_vert := fun {v w} h => ⟨w, h⟩
    symm.symm := fun _ _ h => h.symm }
  have hN : N.IsMatching := by
    rintro v ⟨w, hvw⟩
    refine ⟨w, hvw, ?_⟩
    intro z hvz
    exact f.injective (hM.1.eq_of_adj_left hvz hvw)
  choose mate hmate using (Subgraph.isPerfectMatching_iff.mp hM)
  let outside : ↥(N.vertsᶜ) → ↥((Set.range f)ᶜ) := fun v =>
    ⟨mate (f v), by
      rintro ⟨w, hw⟩
      apply v.property
      exact ⟨w, hw ▸ (hmate (f v)).1⟩⟩
  have hinj : Function.Injective outside := by
    intro v w hvw
    apply Subtype.ext
    apply f.injective
    have hm : mate (f v) = mate (f w) := congrArg Subtype.val hvw
    exact hM.1.eq_of_adj_right ((hmate (f v)).1)
      (hm.symm ▸ (hmate (f w)).1)
  refine ⟨N, hN, ?_⟩
  simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective outside hinj

theorem tutte_violator_congr_outside
    {V : Type*} [Fintype V] {G H : SimpleGraph V} (S : Set V)
    (h : ∀ x ∉ S, ∀ y ∉ S, G.Adj x y ↔ H.Adj x y) :
    G.IsTutteViolator S ↔ H.IsTutteViolator S := by
  have heq : ((⊤ : G.Subgraph).deleteVerts S).coe =
      ((⊤ : H.Subgraph).deleteVerts S).coe := by
    ext x y
    change ((⊤ : G.Subgraph).deleteVerts S).Adj x.val y.val ↔
      ((⊤ : H.Subgraph).deleteVerts S).Adj x.val y.val
    constructor
    · intro hxy
      exact Subgraph.deleteVerts_adj.mpr ⟨by trivial,x.property.2,by trivial,y.property.2,
        (h x x.property.2 y y.property.2).mp (Subgraph.deleteVerts_adj.mp hxy).2.2.2.2⟩
    · intro hxy
      exact Subgraph.deleteVerts_adj.mpr ⟨by trivial,x.property.2,by trivial,y.property.2,
        (h x x.property.2 y y.property.2).mpr (Subgraph.deleteVerts_adj.mp hxy).2.2.2.2⟩
  have hc := congrArg (fun K : SimpleGraph ((⊤ : G.Subgraph).deleteVerts S).verts =>
    K.oddComponents.ncard) heq
  unfold SimpleGraph.IsTutteViolator
  exact ⟨fun hs => hs.trans_eq hc,fun hs => hs.trans_eq hc.symm⟩

theorem odd_components_le_one_of_preconnected
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Preconnected) :
    G.oddComponents.ncard ≤ 1 := by
  letI := hG.subsingleton_connectedComponent
  exact Set.ncard_le_one_of_subsingleton _

theorem universal_extension_matching_free
    {V : Type*} [Fintype V] (G : SimpleGraph V) (m q : ℕ)
    (hcard : Fintype.card V = 2 * m + q + 2)
    (hno : ∀ M : G.Subgraph, M.IsMatching → M.verts.ncard ≤ 2 * m) :
    ((Gᶜ ⊕g (⊥ : SimpleGraph (Fin q)))ᶜ).IsMatchingFree := by
  classical
  let H := (Gᶜ ⊕g (⊥ : SimpleGraph (Fin q)))ᶜ
  let f : G ↪g H := {
    toFun := Sum.inl
    inj' := Sum.inl_injective
    map_rel_iff' := by
      intro x y
      by_cases hxy : G.Adj x y
      · simp [H, hxy, hxy.ne]
      · simp [H, hxy] }
  intro P hP
  obtain ⟨M, hM, hcompl⟩ := matching_restriction_of_perfect_matching f P hP
  have hc : M.vertsᶜ.ncard ≤ q := by
    change M.vertsᶜ.ncard ≤ (Set.range (Sum.inl : V → V ⊕ Fin q))ᶜ.ncard at hcompl
    simpa only [Set.compl_range_inl,
      Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
      Fintype.card_fin] using hcompl
  have hm := hno M hM
  have hsum := Set.ncard_add_ncard_compl M.verts
  simp only [Nat.card_eq_fintype_card] at hsum
  omega

theorem universal_extension_barrier_meets_original
    {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (hG : G.Connected) (heven : Even (Fintype.card V + Fintype.card W))
    (S : Set (V ⊕ W))
    (hS : ((Gᶜ ⊕g (⊥ : SimpleGraph W))ᶜ).IsTutteViolator S) :
    ∃ v : V, Sum.inl v ∈ S := by
  classical
  by_contra! hnot
  let H := (Gᶜ ⊕g (⊥ : SimpleGraph W))ᶜ
  let K := ((⊤ : H.Subgraph).deleteVerts S).coe
  let old : G →g K := {
    toFun := fun v => ⟨Sum.inl v, by exact ⟨by trivial, hnot v⟩⟩
    map_rel' := by
      intro v w hvw
      exact Subgraph.deleteVerts_adj.mpr
        ⟨by trivial, hnot v, by trivial, hnot w, by simpa [H, hvw.ne] using hvw⟩ }
  obtain ⟨v₀⟩ := hG.nonempty
  have hreach : ∀ x, K.Reachable (old v₀) x := by
    rintro ⟨x, hx⟩
    cases x with
    | inl v =>
      have he : (⟨Sum.inl v,hx⟩ : ((⊤ : H.Subgraph).deleteVerts S).verts) = old v := by
        apply Subtype.ext
        rfl
      rw [he]
      exact (hG v₀ v).map old
    | inr w =>
      apply SimpleGraph.Adj.reachable
      exact Subgraph.deleteVerts_adj.mpr
        ⟨by trivial, hnot v₀, by trivial, hx.2, by simp [H]⟩
  have hK : K.Preconnected := fun x y => (hreach x).symm.trans (hreach y)
  have hle := odd_components_le_one_of_preconnected K hK
  have hlt : S.ncard < K.oddComponents.ncard := hS
  have hs0 : S.ncard = 0 := by omega
  have hsEmpty : S = ∅ := (Set.ncard_eq_zero (s := S) (Set.toFinite S)).mp hs0
  have hcardK : Nat.card ((⊤ : H.Subgraph).deleteVerts S).verts =
      Fintype.card V + Fintype.card W := by
    rw [hsEmpty, Subgraph.deleteVerts_empty]
    simp [Nat.card_eq_fintype_card]
  have hodd : Odd K.oddComponents.ncard := by
    have hc : K.oddComponents.ncard = 1 := by omega
    simp [hc]
  have := (odd_ncard_oddComponents K).mp hodd
  exact (Nat.not_odd_iff_even.mpr heven) (hcardK ▸ this)

theorem exists_essential_vertex
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (m : ℕ) (hsize : 2 * m + 2 ≤ Fintype.card V)
    (hno : ∀ M : G.Subgraph, M.IsMatching → M.verts.ncard ≤ 2 * m) :
    ∃ v : V, ∀ M : G.Subgraph, M.IsMatching →
      2 * m ≤ M.verts.ncard → v ∈ M.verts := by
  classical
  let q := Fintype.card V - (2 * m + 2)
  have hcard : Fintype.card V = 2 * m + q + 2 := by omega
  let H := (Gᶜ ⊕g (⊥ : SimpleGraph (Fin q)))ᶜ
  have hfree : H.IsMatchingFree := universal_extension_matching_free G m q hcard hno
  obtain ⟨S, hS⟩ : ∃ S, H.IsTutteViolator S := by
    by_contra! hn
    obtain ⟨P, hP⟩ := (SimpleGraph.tutte (G := H)).mpr hn
    exact hfree P hP
  have heven : Even (Fintype.card V + Fintype.card (Fin q)) := by
    simp only [Fintype.card_fin]
    exact ⟨m + q + 1, by omega⟩
  obtain ⟨v, hvS⟩ := universal_extension_barrier_meets_original G hG heven S hS
  refine ⟨v, ?_⟩
  intro M hM hlarge
  by_contra hv
  have hMcard : M.verts.ncard = 2 * m := le_antisymm (hno M hM) hlarge
  let J := H ⊔ SimpleGraph.fromRel (fun x _ : V ⊕ Fin q => x = Sum.inl v)
  let f : G →g J := {
    toFun := Sum.inl
    map_rel' := by
      intro x y hxy
      exact Or.inl (by simpa [H, hxy.ne] using hxy) }
  let N := M.map f
  have hN : N.IsMatching := hM.map f Sum.inl_injective
  have hNv : N.verts = Sum.inl '' M.verts := rfl
  let U : Set (V ⊕ Fin q) := Sum.inl '' (M.vertsᶜ \ {v})
  let W : Set (V ⊕ Fin q) := insert (Sum.inl v) (Set.range Sum.inr)
  have hd : Disjoint U W := by
    rw [Set.disjoint_left]
    rintro x ⟨u, hu, rfl⟩ hw
    rcases hw with h | ⟨w, hw⟩
    · exact hu.2 (Sum.inl_injective h)
    · cases hw
  have hcover : U ∪ W = N.vertsᶜ := by
    rw [hNv]
    ext x
    cases x with
    | inl u =>
      by_cases huv : u = v
      · simp [U, W, huv, hv]
      · simp [U, W, huv]
    | inr w => simp [U, W]
  have hcomplcard : M.vertsᶜ.ncard = q + 2 := by
    have hh := Set.ncard_add_ncard_compl M.verts
    simp only [Nat.card_eq_fintype_card] at hh
    omega
  have hUcard : U.ncard = q + 1 := by
    rw [Set.ncard_image_of_injective _ Sum.inl_injective]
    rw [Set.ncard_sdiff_singleton_of_mem hv, hcomplcard]
    omega
  have hWcard : W.ncard = q + 1 := by
    rw [Set.ncard_insert_of_notMem (by simp : Sum.inl v ∉ Set.range
      (Sum.inr : Fin q → V ⊕ Fin q))]
    rw [Set.ncard_range_of_injective Sum.inr_injective]
    simp
  have hjoin : ∀ x ∈ U, ∀ y ∈ W, J.Adj x y := by
    rintro x ⟨u, hu, rfl⟩ y hy
    rcases hy with rfl | ⟨w, rfl⟩
    · right
      exact ⟨by simpa using hu.2, Or.inr rfl⟩
    · left
      simp [H]
  obtain ⟨P, hP⟩ := perfect_matching_of_complete_unmatched_join J N hN U W hd
    hcover (hUcard.trans hWcard.symm) hjoin
  have hJS : J.IsTutteViolator S :=
    (tutte_violator_congr_outside S (G := H) (H := J) (by
      intro x hx y hy
      change H.Adj x y ↔ H.Adj x y ∨ (x ≠ y ∧ (x = Sum.inl v ∨ y = Sum.inl v))
      have hnx : x ≠ Sum.inl v := fun h => hx (h.symm ▸ hvS)
      have hny : y ≠ Sum.inl v := fun h => hy (h.symm ▸ hvS)
      simp [hnx, hny])).mp hS
  exact SimpleGraph.not_isTutteViolator_of_isPerfectMatching hP S hJS

#print axioms perfect_matching_of_complete_unmatched_join
#print axioms matching_restriction_of_perfect_matching
#print axioms tutte_violator_congr_outside
#print axioms exists_essential_vertex

end MatchingStability
