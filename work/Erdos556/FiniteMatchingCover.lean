import MatchingTrimming
import Mathlib.Combinatorics.Hall.Basic

/-!
Finite bipartite vertex covers and conversion between edge families and
SimpleGraph matchings. The theorem `finite_konig_cover` is copied verbatim
apart from its name from the accepted proof
`proofs/Erdos1088.erdos_1088.lean`, theorem `E1088.konig_cover`.
The matching adapters are new. Credit for the new adapters: @fqlx.
-/

open SimpleGraph Finset

namespace MatchingStability

theorem finite_konig_cover {α β : Type*} [DecidableEq α] [DecidableEq β] (L : Finset α)
    (N : α → Finset β) (m : ℕ)
    (hno : ∀ M : Finset (α × β), (∀ p ∈ M, p.1 ∈ L ∧ p.2 ∈ N p.1) →
      (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 ∨ p.2 = q.2 → p = q) → M.card < m) :
    ∃ A ⊆ L, ∃ B : Finset β, (∀ a ∈ L, a ∉ A → N a ⊆ B) ∧ A.card + B.card < m := by
  classical
  have hm : 0 < m := hno ∅ (by simp) (by simp)
  by_cases hβ : Nonempty β
  swap
  · exact ⟨∅, empty_subset _, ∅, fun a _ _ b _ => (hβ ⟨b⟩).elim, by simpa using hm⟩
  obtain ⟨b0⟩ := hβ
  obtain ⟨S, hS, hmax⟩ := exists_max_image L.powerset
    (fun S => (S.card : ℤ) - (S.biUnion N).card) ⟨∅, empty_mem_powerset _⟩
  rw [mem_powerset] at hS
  set d : ℤ := (S.card : ℤ) - (S.biUnion N).card with hd
  have hd0 : 0 ≤ d := by
    have := hmax ∅ (empty_mem_powerset _); simpa using this
  set d' := d.toNat with hd'
  have hdd : (d' : ℤ) = d := Int.toNat_of_nonneg hd0
  let t : {a // a ∈ L} → Finset (β ⊕ Fin d') := fun a => (N a.1).disjSum Finset.univ
  have hHall : ∀ s : Finset {a // a ∈ L}, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨a0, ha0⟩
    · simp
    set s' := s.map (Function.Embedding.subtype _) with hs'
    have hs'L : s' ⊆ L := by
      intro a ha; obtain ⟨x, -, rfl⟩ := mem_map.1 ha; exact x.2
    have hsub : (s'.biUnion N).disjSum (Finset.univ : Finset (Fin d')) ⊆ s.biUnion t := by
      intro z hz
      rcases z with b | i
      · rw [inl_mem_disjSum, mem_biUnion] at hz
        obtain ⟨a, ha, hb⟩ := hz
        obtain ⟨x, hx, rfl⟩ := mem_map.1 ha
        exact mem_biUnion.2 ⟨x, hx, inl_mem_disjSum.2 hb⟩
      · exact mem_biUnion.2 ⟨a0, ha0, inr_mem_disjSum.2 (mem_univ _)⟩
    have h1 := card_le_card hsub
    rw [card_disjSum, card_univ, Fintype.card_fin] at h1
    have h2 := hmax s' (mem_powerset.2 hs'L)
    have h3 : s'.card = s.card := card_map _
    have : (s.card : ℤ) ≤ (s'.biUnion N).card + d' := by rw [hdd]; omega
    omega
  obtain ⟨f, hfinj, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hHall
  set Ll := (Finset.univ : Finset {a // a ∈ L}).filter fun a => (f a).isLeft with hLl
  set Lr := (Finset.univ : Finset {a // a ∈ L}).filter fun a => ¬ (f a).isLeft with hLr
  let g : {a // a ∈ L} → β := fun a => Sum.elim id (fun _ => b0) (f a)
  have hgL : ∀ a ∈ Ll, f a = Sum.inl (g a) := by
    intro a ha
    have := (mem_filter.1 ha).2
    simp only [g]
    rcases h : f a with b | i
    · rfl
    · rw [h] at this; simp at this
  set M := Ll.image fun a => (a.1, g a) with hM
  have hMprop : ∀ p ∈ M, p.1 ∈ L ∧ p.2 ∈ N p.1 := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
    refine ⟨a.2, ?_⟩
    have := hft a
    rw [hgL a ha] at this
    exact inl_mem_disjSum.1 this
  have hMinj : ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 ∨ p.2 = q.2 → p = q := by
    intro p hp q hq h
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
    obtain ⟨a', ha', rfl⟩ := mem_image.1 hq
    rcases h with h | h
    · have : a = a' := Subtype.ext h
      rw [this]
    · have : f a = f a' := by rw [hgL a ha, hgL a' ha']; simp only at h; rw [h]
      rw [hfinj this]
  have hMcard : M.card = Ll.card :=
    card_image_of_injective _ (fun a a' h => Subtype.ext (Prod.ext_iff.1 h).1)
  have hLrcard : Lr.card ≤ d' := by
    have hmaps : ∀ a ∈ Lr, f a ∈ (Finset.univ : Finset (Fin d')).map Function.Embedding.inr := by
      intro a ha
      have := (mem_filter.1 ha).2
      rcases h : f a with b | i
      · rw [h] at this; simp at this
      · exact mem_map.2 ⟨i, mem_univ _, rfl⟩
    have := card_le_card_of_injOn f hmaps (fun x _ y _ h => hfinj h)
    simpa using this
  have hsplit : Ll.card + Lr.card = L.card := by
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_coe]
  have hMlt := hno M hMprop hMinj
  refine ⟨L \ S, sdiff_subset, S.biUnion N, ?_, ?_⟩
  · intro a ha haA
    have haS : a ∈ S := by
      by_contra h; exact haA (mem_sdiff.2 ⟨ha, h⟩)
    exact subset_biUnion_of_mem N haS
  · rw [card_sdiff_of_subset hS]
    have hSL := card_le_card hS
    have : ((L.card - S.card + (S.biUnion N).card : ℕ) : ℤ) = L.card - d := by
      push_cast [Nat.cast_sub hSL]; rw [hd]; ring
    have h4 : (L.card : ℤ) - d < m := by rw [← hdd]; omega
    omega

theorem matching_of_injective_endpoints
    {V I : Type*} [Fintype V] [Fintype I] (G : SimpleGraph V)
    (left right : I → V) (hleft : Function.Injective left) (hright : Function.Injective right)
    (hdisj : ∀ i j, left i ≠ right j) (hedges : ∀ i, G.Adj (left i) (right i)) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      M.verts = Set.range left ∪ Set.range right ∧ M.verts.ncard = 2 * Fintype.card I := by
  classical
  let eL := Equiv.ofInjective left hleft
  let eR := Equiv.ofInjective right hright
  let e : Set.range left ≃ Set.range right := eL.symm.trans eR
  have hd : Disjoint (Set.range left) (Set.range right) := by
    rw [Set.disjoint_left]
    rintro x ⟨i, rfl⟩ ⟨j, h⟩
    exact hdisj i j h.symm
  have hadj : ∀ x : Set.range left, G.Adj x (e x) := by
    intro x
    have hx : left (eL.symm x) = x := Equiv.apply_ofInjective_symm hleft x
    change G.Adj x (right (eL.symm x))
    rw [← hx]
    exact hedges _
  obtain ⟨M, hMv, hM⟩ := Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv hd e hadj
  refine ⟨M, hM, hMv, ?_⟩
  rw [hMv, Set.ncard_union_eq hd, Set.ncard_range_of_injective hleft,
    Set.ncard_range_of_injective hright, Nat.card_eq_fintype_card]
  omega

theorem bipartite_vertex_cover
    {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V)
    (hdisj : Disjoint A B) (s : ℕ)
    (hbound : ∀ M : G.Subgraph, M.IsMatching → M.verts.ncard < 2 * s) :
    ∃ X ⊆ A, ∃ Y ⊆ B, X.card + Y.card < s ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a ∈ X ∨ b ∈ Y := by
  classical
  let neighbors : V → Finset V := fun a => B.filter (G.Adj a)
  have hno : ∀ P : Finset (V × V),
      (∀ p ∈ P, p.1 ∈ A ∧ p.2 ∈ neighbors p.1) →
      (∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 ∨ p.2 = q.2 → p = q) → P.card < s := by
    intro P hP huniq
    let left : P → V := fun p => p.val.1
    let right : P → V := fun p => p.val.2
    have hleft : Function.Injective left := by
      intro p q h
      exact Subtype.ext (huniq p p.property q q.property (Or.inl h))
    have hright : Function.Injective right := by
      intro p q h
      exact Subtype.ext (huniq p p.property q q.property (Or.inr h))
    have hd : ∀ p q, left p ≠ right q := by
      intro p q h
      have hqB : right q ∈ B := (Finset.mem_filter.mp (hP q q.property).2).1
      have hpB : left p ∈ B := h.symm ▸ hqB
      exact Finset.disjoint_left.mp hdisj (hP p p.property).1
        hpB
    have he : ∀ p, G.Adj (left p) (right p) := fun p =>
      (Finset.mem_filter.mp (hP p p.property).2).2
    obtain ⟨M, hM, _, hc⟩ := matching_of_injective_endpoints G left right hleft hright hd he
    have hlt := hbound M hM
    simp only [Fintype.card_coe] at hc
    omega
  obtain ⟨X, hXA, Y₀, hcover, hcard⟩ := finite_konig_cover A neighbors s hno
  refine ⟨X, hXA, Y₀ ∩ B, Finset.inter_subset_right, ?_, ?_⟩
  · have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := Y₀) (s₂ := B))
    omega
  · intro a ha b hb hab
    by_cases hx : a ∈ X
    · exact Or.inl hx
    · exact Or.inr (Finset.mem_inter.mpr
        ⟨hcover a ha hx (Finset.mem_filter.mpr ⟨hb, hab⟩), hb⟩)

#print axioms finite_konig_cover
#print axioms matching_of_injective_endpoints
#print axioms bipartite_vertex_cover

end MatchingStability
