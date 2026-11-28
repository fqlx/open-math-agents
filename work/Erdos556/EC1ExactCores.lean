import EC1Pattern
import EC1Cleaning
import EC1CrossEdges

open Finset SimpleGraph EC1Pattern

namespace EC1ExactCores

theorem delete_twenty_four {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (m d : ℕ)
    (hm : 4 ≤ m)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hsize : ∀ i, m / 2 + 2 * d + 2 ≤ (W i).card)
    (hholes : ∀ i j, i ≠ j → ∀ x ∈ W i,
      ((W j).filter (fun y => ¬ (c (pairColour i j)).Adj x y)).card ≤ d)
    (hcolour : ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y)
    (hno : ∀ k, ¬ cycleGraph (2 * m) ⊑ c k) :
    ∃ E : Finset V, E.card ≤ 24 ∧
      (∀ i, (W i).card ≤ (W i \ E).card + 24) ∧
      ∀ i j, i ≠ j → ∀ x ∈ W i \ E, ∀ y ∈ W j \ E,
        (c (pairColour i j)).Adj x y := by
  classical
  let r := m / 2
  let s := m - 1 - r
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hs : 1 ≤ s := by dsimp [s, r]; omega
  have hs_le : s ≤ r := by dsimp [s, r]; omega
  have hrs : r + s + 1 = m := by dsimp [s, r]; omega
  have hpair (i j : Fin 4) (k : Fin 3) (hij : i ≠ j)
      (hwrong : k ≠ pairColour i j) :
      ∀ a₁ ∈ W i, ∀ b₁ ∈ W j, ∀ a₂ ∈ W i, ∀ b₂ ∈ W j,
        (c k).Adj a₁ b₁ → (c k).Adj a₂ b₂ → a₁ = a₂ ∨ b₁ = b₂ := by
    obtain ⟨hiD, hBj, hBD⟩ := different_components hij hwrong
    apply EC1CrossEdges.no_disjoint_cross_edges_of_no_cycle
      (c k) (W i) (W (partner k i)) (W j) (W (partner k j)) (d:=d) hr hs
    · have h := hsize i
      dsimp [r] at *
      omega
    · have h := hsize (partner k i)
      dsimp [r] at *
      omega
    · have h := hsize j
      dsimp [r] at *
      omega
    · have h := hsize (partner k j)
      dsimp [r] at *
      omega
    · exact hdis i (partner k i) (partner_ne k i).symm
    · exact hdis j (partner k j) (partner_ne k j).symm
    · exact disjoint_union_left.mpr
        ⟨disjoint_union_right.mpr ⟨hdis i j hij, hdis i (partner k j) hiD⟩,
          disjoint_union_right.mpr
            ⟨hdis (partner k i) j hBj, hdis (partner k i) (partner k j) hBD⟩⟩
    · simpa only [partner_colour] using hholes i (partner k i) (partner_ne k i).symm
    · simpa only [partner_colour] using hholes j (partner k j) (partner_ne k j).symm
    · rw [hrs]
      exact hno k
  have hcover (p : WrongPair) :
      ∃ S : Finset V, S ⊆ W p.val.1 ∪ W p.val.2.1 ∧ S.card ≤ 2 ∧
        ∀ x ∈ W p.val.1 \ S, ∀ y ∈ W p.val.2.1 \ S, ¬ (c p.val.2.2).Adj x y := by
    exact EC1Cleaning.two_vertex_cover_of_no_disjoint_cross_edges
      (W p.val.1) (W p.val.2.1) (c p.val.2.2).Adj
      (hpair _ _ _ (ne_of_lt p.property.1) p.property.2)
  choose S hSsub hScard hSfree using hcover
  let E := univ.biUnion S
  have hSE (p : WrongPair) : S p ⊆ E :=
    fun x hx => mem_biUnion.mpr ⟨p, mem_univ _, hx⟩
  have hEcard : E.card ≤ 24 := by
    calc
      E.card ≤ ∑ p : WrongPair, (S p).card := card_biUnion_le
      _ ≤ ∑ _p : WrongPair, 2 := by
        apply sum_le_sum
        intro p _
        exact hScard p
      _ = 24 := by simp [card_wrongPair]
  refine ⟨E, hEcard, ?_, ?_⟩
  · intro i
    have hsub : W i ⊆ (W i \ E) ∪ E := by
      intro x hx
      by_cases hxE : x ∈ E
      · exact mem_union_right _ hxE
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxE⟩)
    have hc := (card_le_card hsub).trans (card_union_le ..)
    omega
  · intro i j hij x hx y hy
    have hxy : x ≠ y := by
      intro he
      exact Finset.disjoint_left.mp (hdis i j hij) (mem_sdiff.mp hx).1
        (he.symm ▸ (mem_sdiff.mp hy).1)
    obtain ⟨k, hk⟩ := hcolour x y hxy
    by_cases hgood : k = pairColour i j
    · simpa only [hgood] using hk
    · by_cases hlt : i < j
      · let p : WrongPair := ⟨(i, j, k), hlt, hgood⟩
        have hx' : x ∈ W i \ S p :=
          mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun h => (mem_sdiff.mp hx).2 (hSE p h)⟩
        have hy' : y ∈ W j \ S p :=
          mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, fun h => (mem_sdiff.mp hy).2 (hSE p h)⟩
        exact (hSfree p x hx' y hy' hk).elim
      · have hlt' : j < i := by omega
        have hwrong : k ≠ pairColour j i := by
          rw [pairColour_symm j i]
          exact hgood
        let p : WrongPair := ⟨(j, i, k), hlt', hwrong⟩
        have hx' : x ∈ W i \ S p :=
          mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun h => (mem_sdiff.mp hx).2 (hSE p h)⟩
        have hy' : y ∈ W j \ S p :=
          mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, fun h => (mem_sdiff.mp hy).2 (hSE p h)⟩
        exact (hSfree p y hy' x hx' hk.symm).elim

#print axioms delete_twenty_four

end EC1ExactCores
