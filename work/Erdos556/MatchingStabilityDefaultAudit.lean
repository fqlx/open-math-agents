import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Tactic
import ConnectedMatchingSupport

section AuditEssentialVertex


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

end AuditEssentialVertex

section AuditMatchingTrimming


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

end AuditMatchingTrimming

section AuditSaturatedStar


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
    have hc := odd_components_ncard_eq_of_reachable_eq hreach
    change S.ncard < K.oddComponents.ncard at hS
    change S.ncard < ((⊤ : J.Subgraph).deleteVerts S).coe.oddComponents.ncard
    exact hS.trans_eq hc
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

end AuditSaturatedStar

section AuditUniversalMatchingStar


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

end AuditUniversalMatchingStar

section AuditConnectedMatchingDeletion


/-!
Deleting one essential vertex from the unique component containing a large
connected matching. This is the induction step's matching-theoretic input.
Credit: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

theorem matching_card_even
    {V : Type*} [Fintype V] {G : SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching) :
    Even M.verts.ncard := by
  classical
  simpa only [← Set.ncard_eq_toFinset_card'] using hM.even_card

theorem matching_card_le_of_lt_two_succ
    {V : Type*} [Fintype V] {G : SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching)
    (m : ℕ) (hcard : M.verts.ncard < 2 * (m + 1)) : M.verts.ncard ≤ 2 * m := by
  obtain ⟨k, hk⟩ := matching_card_even M hM
  omega

theorem exists_essential_vertex_of_no_larger_CM
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (m : ℕ) (hsize : 2 * m + 2 ≤ Fintype.card V) (hno : ¬ HasCM G (m + 1)) :
    ∃ v : V, ∀ M : G.Subgraph, M.IsMatching →
      2 * m ≤ M.verts.ncard → v ∈ M.verts := by
  apply exists_essential_vertex G hG m hsize
  intro M hM
  exact matching_card_le_of_lt_two_succ M hM m
    ((not_hasCM_iff_of_preconnected (m + 1) hG.preconnected).mp hno M hM)

theorem matching_induce_with_verts
    {V : Type*} (G : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching)
    (S : Set V) (hMS : M.verts ⊆ S) :
    ∃ N : (G.induce S).Subgraph, N.IsMatching ∧
      N.verts = Subtype.val ⁻¹' M.verts ∧ N.verts.ncard = M.verts.ncard := by
  let N : (G.induce S).Subgraph := {
    verts := Subtype.val ⁻¹' M.verts
    Adj := fun u v => M.Adj u.val v.val
    adj_sub := fun h => M.adj_sub h
    edge_vert := fun h => M.edge_vert h
    symm.symm := fun _ _ h => h.symm }
  refine ⟨N, ?_, rfl, ?_⟩
  · intro v hv
    obtain ⟨w, hvw, huniq⟩ := hM hv
    refine ⟨⟨w, hMS hvw.snd_mem⟩, hvw, ?_⟩
    intro z hz
    exact Subtype.ext (huniq z hz)
  · apply Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
    intro v hv
    exact ⟨⟨v, hMS hv⟩, rfl⟩

theorem HasCM.exists_component
    {V : Type*} {G : SimpleGraph V} {s : ℕ} (hs : 1 ≤ s) (h : HasCM G s) :
    ∃ C : G.ConnectedComponent, HasCM C.toSimpleGraph s := by
  obtain ⟨M, hM, hsize, hcon⟩ := h
  obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (by omega : M.verts.ncard ≠ 0)
  let C := G.connectedComponentMk v
  have hMC : M.verts ⊆ C.supp := by
    intro u hu
    exact ConnectedComponent.sound (hcon u hu v hv)
  obtain ⟨N, hN, _, hcard⟩ := matching_induce_with_verts G M hM C.supp hMC
  refine ⟨C, HasCM.of_preconnected C.connected_toSimpleGraph.preconnected N hN ?_⟩
  simpa only [hcard] using hsize

theorem component_unique_of_large_CM_components
    {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (hsize : Fintype.card V ≤ 4 * m + 3)
    (hlarge : ∀ C : G.ConnectedComponent, HasCM C.toSimpleGraph m →
      2 * m + 2 ≤ C.supp.ncard)
    (C D : G.ConnectedComponent) (hC : HasCM C.toSimpleGraph m)
    (hD : HasCM D.toSimpleGraph m) : C = D := by
  by_contra hne
  have hd : Disjoint C.supp D.supp := pairwise_disjoint_supp_connectedComponent G hne
  have hc := hlarge C hC
  have hd' := hlarge D hD
  have hsum := Set.ncard_union_eq hd
  have hbound := Set.ncard_le_card (C.supp ∪ D.supp)
  simp only [Nat.card_eq_fintype_card] at hbound
  omega

theorem exists_vertex_killing_CM
    {V : Type*} [Fintype V] (G : SimpleGraph V) (v₀ : V) (m : ℕ) (hm : 1 ≤ m)
    (hsize : Fintype.card V ≤ 4 * m + 3) (hno : ¬ HasCM G (m + 1))
    (hlarge : ∀ C : G.ConnectedComponent, HasCM C.toSimpleGraph m →
      2 * m + 2 ≤ C.supp.ncard) :
    ∃ v : V, ¬ HasCM (G.induce ({v}ᶜ : Set V)) m := by
  classical
  by_cases hCM : HasCM G m
  swap
  · refine ⟨v₀, fun h => hCM (h.map (Embedding.induce _).toHom Subtype.val_injective)⟩
  obtain ⟨C, hC⟩ := hCM.exists_component hm
  have hCsize : 2 * m + 2 ≤ Fintype.card C := by
    rw [← Nat.card_eq_fintype_card]
    change 2 * m + 2 ≤ Nat.card C.supp
    simpa only [Nat.card_coe_set_eq] using hlarge C hC
  have hCno : ¬ HasCM C.toSimpleGraph (m + 1) := fun h =>
    hno (h.map C.toSimpleGraph_hom Subtype.val_injective)
  obtain ⟨v, hv⟩ := exists_essential_vertex_of_no_larger_CM C.toSimpleGraph
    C.connected_toSimpleGraph m hCsize hCno
  refine ⟨v, ?_⟩
  rintro ⟨M, hM, hMsize, hMcon⟩
  let f : (G.induce ({(v : V)}ᶜ : Set V)) →g G := (Embedding.induce _).toHom
  let N := M.map f
  have hN : N.IsMatching := hM.map f Subtype.val_injective
  have hNv : N.verts = Subtype.val '' M.verts := rfl
  have hNsize : 2 * m ≤ N.verts.ncard := by
    rw [hNv, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hMsize
  have hNcon : ∀ u ∈ N.verts, ∀ w ∈ N.verts, G.Reachable u w := by
    simp only [hNv, Set.mem_image]
    rintro u ⟨u', hu', rfl⟩ w ⟨w', hw', rfl⟩
    exact (hMcon u' hu' w' hw').map f
  have hvNot : (v : V) ∉ N.verts := by
    rw [hNv]
    rintro ⟨w, _, hw⟩
    exact w.property hw
  obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero (by omega : N.verts.ncard ≠ 0)
  let D := G.connectedComponentMk u
  have hND : N.verts ⊆ D.supp := by
    intro w hw
    exact ConnectedComponent.sound (hNcon w hw u hu)
  obtain ⟨N_D, hN_D, _, hN_Dcard⟩ := matching_induce_with_verts G N hN D.supp hND
  have hD : HasCM D.toSimpleGraph m :=
    HasCM.of_preconnected D.connected_toSimpleGraph.preconnected N_D hN_D
      (by simpa only [hN_Dcard] using hNsize)
  have hDC : D = C := component_unique_of_large_CM_components G m hsize hlarge D C hD hC
  have hNC : N.verts ⊆ C.supp := hDC ▸ hND
  obtain ⟨N_C, hN_C, hN_Cverts, hN_Ccard⟩ := matching_induce_with_verts G N hN C.supp hNC
  have hvC := hv N_C hN_C (by simpa only [hN_Ccard] using hNsize)
  rw [hN_Cverts] at hvC
  exact hvNot hvC

#print axioms exists_essential_vertex_of_no_larger_CM
#print axioms HasCM.exists_component
#print axioms exists_vertex_killing_CM

end MatchingStability

end AuditConnectedMatchingDeletion

