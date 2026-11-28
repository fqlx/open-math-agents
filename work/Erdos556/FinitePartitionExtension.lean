import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
Extending disjoint finite cores to a partition and counting the ordered pairs
whose prescribed relation may fail after the extension. Credit: @fqlx.
-/

open Finset
open scoped BigOperators

namespace FinitePartitionExtension

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def outside (W : I → Finset V) : Finset V := univ \ univ.biUnion W

def extend (W : I → Finset V) (j : I) (i : I) : Finset V :=
  if i = j then W i ∪ outside W else W i

theorem mem_extend_iff (W : I → Finset V) (j i : I) (v : V) :
    v ∈ extend W j i ↔ v ∈ W i ∨ i = j ∧ v ∈ outside W := by
  by_cases h : i = j <;> simp [extend,h]

theorem outside_not_mem (W : I → Finset V) (i : I) {v : V}
    (hv : v ∈ outside W) : v ∉ W i := by
  intro hi
  exact (mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)

theorem outside_disjoint (W : I → Finset V) (i : I) : Disjoint (W i) (outside W) := by
  rw [Finset.disjoint_left]
  exact fun _ hi ho => outside_not_mem W i ho hi

theorem subset_extend (W : I → Finset V) (j i : I) : W i ⊆ extend W j i :=
  fun _ hv => (mem_extend_iff W j i _).mpr (Or.inl hv)

theorem extend_disjoint (W : I → Finset V) (j : I)
    (hdis : ∀ i k, i ≠ k → Disjoint (W i) (W k)) :
    ∀ i k, i ≠ k → Disjoint (extend W j i) (extend W j k) := by
  intro i k hik
  rw [Finset.disjoint_left]
  intro v hvi hvk
  rcases (mem_extend_iff W j i v).mp hvi with hi | ⟨hij,ho⟩ <;>
    rcases (mem_extend_iff W j k v).mp hvk with hk | ⟨hkj,ho'⟩
  · exact Finset.disjoint_left.mp (hdis i k hik) hi hk
  · exact outside_not_mem W i ho' hi
  · exact outside_not_mem W k ho hk
  · exact hik (hij.trans hkj.symm)

theorem extend_cover (W : I → Finset V) (j : I) :
    univ.biUnion (extend W j) = univ := by
  apply eq_univ_of_forall
  intro v
  by_cases h : ∃ i, v ∈ W i
  · obtain ⟨i,hi⟩ := h
    exact mem_biUnion.mpr ⟨i,mem_univ _,subset_extend W j i hi⟩
  · have ho : v ∈ outside W := by
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro hv
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
      exact h ⟨i,hi⟩
    exact mem_biUnion.mpr ⟨j,mem_univ _,
      (mem_extend_iff W j j v).mpr (Or.inr ⟨rfl,ho⟩)⟩

theorem extend_card (W : I → Finset V) (j i : I) :
    (extend W j i).card = (W i).card + if i = j then (outside W).card else 0 := by
  by_cases h : i = j
  · simp only [extend,if_pos h]
    exact card_union_of_disjoint (outside_disjoint W i)
  · simp [extend,h]

theorem outside_card (W : I → Finset V)
    (hdis : ∀ i k, i ≠ k → Disjoint (W i) (W k)) :
    (outside W).card = Fintype.card V - ∑ i, (W i).card := by
  have hc : (univ.biUnion W).card = ∑ i, (W i).card :=
    card_biUnion (fun i _ k _ hik => hdis i k hik)
  rw [outside,card_sdiff_of_subset (subset_univ _),card_univ,hc]

theorem selected_extension_difference_subset (W : I → Finset V) (j : I) (S : Finset I) :
    S.biUnion (extend W j) \ S.biUnion W ⊆ outside W := by
  intro v hv
  obtain ⟨hvT,hvW⟩ := mem_sdiff.mp hv
  obtain ⟨i,hi,hvi⟩ := mem_biUnion.mp hvT
  rcases (mem_extend_iff W j i v).mp hvi with hvi | ⟨_,ho⟩
  · exact (hvW (mem_biUnion.mpr ⟨i,hi,hvi⟩)).elim
  · exact ho

/-- The failure set lies among pairs with at least one newly added endpoint. -/
theorem failures_card_le
    (R : V → V → Prop) [DecidableRel R]
    (A B U W : Finset V) (d N : ℕ)
    (hA : (A \ U).card ≤ d) (hB : (B \ W).card ≤ d)
    (hAN : A.card ≤ N) (hBN : B.card ≤ N)
    (hgood : ∀ u ∈ U, ∀ w ∈ W, R u w) :
    ((A.product B).filter (fun p => ¬ R p.1 p.2)).card ≤ 2 * d * N := by
  have hsub : (A.product B).filter (fun p => ¬ R p.1 p.2) ⊆
      (A \ U).product B ∪ A.product (B \ W) := by
    intro p hp
    obtain ⟨hpAB,hpR⟩ := mem_filter.mp hp
    obtain ⟨hpA,hpB⟩ := mem_product.mp hpAB
    by_cases hpU : p.1 ∈ U
    · have hpW : p.2 ∉ W := fun h => hpR (hgood p.1 hpU p.2 h)
      exact mem_union_right _ (mem_product.mpr ⟨hpA,mem_sdiff.mpr ⟨hpB,hpW⟩⟩)
    · exact mem_union_left _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨hpA,hpU⟩,hpB⟩)
  calc
    _ ≤ ((A \ U).product B ∪ A.product (B \ W)).card := card_le_card hsub
    _ ≤ ((A \ U).product B).card + (A.product (B \ W)).card := card_union_le _ _
    _ = (A \ U).card * B.card + A.card * (B \ W).card := by simp only [Finset.product_eq_sprod,card_product]
    _ ≤ d * N + N * d := Nat.add_le_add (Nat.mul_le_mul hA hBN) (Nat.mul_le_mul hAN hB)
    _ = 2 * d * N := by ring

theorem extended_failures_card_le (W : I → Finset V) (j : I) (S T : Finset I)
    (R : V → V → Prop) [DecidableRel R]
    (hgood : ∀ u ∈ S.biUnion W, ∀ v ∈ T.biUnion W, R u v) :
    (((S.biUnion (extend W j)).product (T.biUnion (extend W j))).filter
      (fun p => ¬ R p.1 p.2)).card ≤ 2 * (outside W).card * Fintype.card V := by
  exact failures_card_le R _ _ (S.biUnion W) (T.biUnion W) _ _
    (card_le_card (selected_extension_difference_subset W j S))
    (card_le_card (selected_extension_difference_subset W j T))
    (card_le_univ _) (card_le_univ _) hgood

theorem assignment_of_partition (T : I → Finset V)
    (hdis : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hcover : univ.biUnion T = univ) :
    ∃ f : V → I, ∀ v i, f v = i ↔ v ∈ T i := by
  classical
  have hv : ∀ v : V, ∃ i, v ∈ T i := by
    intro v
    have hm : v ∈ univ.biUnion T := hcover.symm ▸ mem_univ v
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hm
    exact ⟨i,hi⟩
  choose f hf using hv
  refine ⟨f,fun v i => ⟨?_,?_⟩⟩
  · intro h
    simpa [h] using hf v
  · intro hi
    by_contra hn
    exact Finset.disjoint_left.mp (hdis (f v) i hn) (hf v) hi

#print axioms extend_disjoint
#print axioms outside_card
#print axioms extended_failures_card_le
#print axioms assignment_of_partition

end FinitePartitionExtension
