import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Finite cleaning helpers for balanced EC1

The density-to-degree estimate follows the elementary hole-counting argument
used in PR14987 by @tgg6956g2z-bot. The simultaneous four-block cleaning and
two-endpoint deletion lemmas are independent finite statements.
-/

open SimpleGraph Finset

namespace EC1Cleaning

theorem bad_card_le_of_hole_sum {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) (d : ℕ)
    (hsum : ∑ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card ≤ d * d) :
    (X.filter (fun x => d < (Y.filter (fun y => ¬ G.Adj x y)).card)).card ≤ d := by
  classical
  let bad := X.filter (fun x => d < (Y.filter (fun y => ¬ G.Adj x y)).card)
  have hlow : bad.card * (d + 1) ≤ ∑ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card := by
    calc
      bad.card * (d + 1) = ∑ _x ∈ bad, (d + 1) := by simp
      _ ≤ ∑ x ∈ bad, (Y.filter (fun y => ¬ G.Adj x y)).card := by
        apply Finset.sum_le_sum
        intro x hx
        exact (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  change bad.card ≤ d
  by_contra! h
  have hle : (d + 1) * (d + 1) ≤ d * d :=
    (Nat.mul_le_mul_right (d + 1) h).trans (hlow.trans hsum)
  nlinarith only [hle]

theorem bad_card_le_of_dense {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) (d : ℕ) (α : ℝ)
    (hα : α * (X.card : ℝ) * (Y.card : ℝ) ≤ (d : ℝ) * d)
    (hdense : (1 - α) * (X.card : ℝ) * (Y.card : ℝ) ≤
      ∑ x ∈ X, ((Y.filter (G.Adj x)).card : ℝ)) :
    (X.filter (fun x => d < (Y.filter (fun y => ¬ G.Adj x y)).card)).card ≤ d := by
  apply bad_card_le_of_hole_sum
  have hpart : ∀ x ∈ X,
      (Y.filter (G.Adj x)).card + (Y.filter (fun y => ¬ G.Adj x y)).card = Y.card :=
    fun x _ => Finset.card_filter_add_card_filter_not (G.Adj x)
  have hsum_nat : (∑ x ∈ X, (Y.filter (G.Adj x)).card) +
      (∑ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card) = X.card * Y.card := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ x ∈ X, ((Y.filter (G.Adj x)).card + (Y.filter (fun y => ¬ G.Adj x y)).card)
          = ∑ _x ∈ X, Y.card := Finset.sum_congr rfl hpart
      _ = X.card * Y.card := by simp
  have hsum_real : (∑ x ∈ X, ((Y.filter (fun y => ¬ G.Adj x y)).card : ℝ)) ≤
      (d : ℝ) * d := by
    have h : ((∑ x ∈ X, (Y.filter (G.Adj x)).card : ℕ) : ℝ) +
        ((∑ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card : ℕ) : ℝ) =
        (X.card : ℝ) * Y.card := by exact_mod_cast hsum_nat
    push_cast at h
    nlinarith
  exact_mod_cast hsum_real

theorem four_block_degree_cleaning {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (κ : Fin 4 → Fin 4 → Fin 3) (W : Fin 4 → Finset V) (d : ℕ)
    (hbad : ∀ i j, i ≠ j →
      ((W i).filter (fun x => d < ((W j).filter (fun y => ¬ (c (κ i j)).Adj x y)).card)).card ≤ d) :
    ∃ K : Fin 4 → Finset V,
      (∀ i, K i ⊆ W i) ∧
      (∀ i, (W i).card ≤ (K i).card + 3 * d) ∧
      (∀ i j, i ≠ j → ∀ x ∈ K i,
        ((K j).filter (fun y => ¬ (c (κ i j)).Adj x y)).card ≤ d) := by
  classical
  let bad (i j : Fin 4) :=
    (W i).filter (fun x => d < ((W j).filter (fun y => ¬ (c (κ i j)).Adj x y)).card)
  let B (i : Fin 4) := (univ.erase i).biUnion (bad i)
  let K (i : Fin 4) := W i \ B i
  have hKW (i) : K i ⊆ W i := sdiff_subset
  have hBW (i) : B i ⊆ W i := by
    intro x hx
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hj).1
  have hBcard (i : Fin 4) : (B i).card ≤ 3 * d := by
    calc
      (B i).card ≤ ∑ j ∈ univ.erase i, (bad i j).card := card_biUnion_le
      _ ≤ ∑ _j ∈ univ.erase i, d := by
        apply sum_le_sum
        intro j hj
        exact hbad i j (Ne.symm (mem_erase.mp hj).1)
      _ = 3 * d := by simp
  refine ⟨K, hKW, ?_, ?_⟩
  · intro i
    have h := card_sdiff_add_card_eq_card (hBW i)
    change (K i).card + (B i).card = (W i).card at h
    have hb := hBcard i
    omega
  · intro i j hij x hx
    have hmiss : ((W j).filter (fun y => ¬ (c (κ i j)).Adj x y)).card ≤ d := by
      by_contra! h
      apply (mem_sdiff.mp hx).2
      exact mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩,
        mem_filter.mpr ⟨(mem_sdiff.mp hx).1, h⟩⟩
    exact (card_le_card (filter_subset_filter _ (hKW j))).trans hmiss

/-- If no two cross edges have distinct endpoints on both sides, deleting the
endpoints of one edge removes every cross edge. This deliberately uses two
vertices rather than the sharper one-vertex star conclusion. -/
theorem two_vertex_cover_of_no_disjoint_cross_edges {V : Type*} [DecidableEq V]
    (X Y : Finset V) (R : V → V → Prop)
    (hno : ∀ x ∈ X, ∀ y ∈ Y, ∀ x' ∈ X, ∀ y' ∈ Y,
      R x y → R x' y' → x = x' ∨ y = y') :
    ∃ S : Finset V, S ⊆ X ∪ Y ∧ S.card ≤ 2 ∧
      ∀ x ∈ X \ S, ∀ y ∈ Y \ S, ¬ R x y := by
  classical
  by_cases hedge : ∃ x ∈ X, ∃ y ∈ Y, R x y
  · obtain ⟨a, ha, b, hb, hab⟩ := hedge
    refine ⟨{a, b}, ?_, ?_, ?_⟩
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_union_left _ ha
      · exact mem_union_right _ hb
    · have h := card_insert_le a ({b} : Finset V)
      simpa using h
    · intro x hx y hy hxy
      rcases hno x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 a ha b hb hxy hab with h | h
      · exact (mem_sdiff.mp hx).2 (by simp [h])
      · exact (mem_sdiff.mp hy).2 (by simp [h])
  · refine ⟨∅, empty_subset _, by simp, ?_⟩
    intro x hx y hy hxy
    exact hedge ⟨x, (mem_sdiff.mp hx).1, y, (mem_sdiff.mp hy).1, hxy⟩

#print axioms bad_card_le_of_dense
#print axioms four_block_degree_cleaning
#print axioms two_vertex_cover_of_no_disjoint_cross_edges

end EC1Cleaning
