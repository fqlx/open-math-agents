import ConnectedMatchingModify
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open SimpleGraph Set Finset
open scoped BigOperators

namespace MatchingStability

/-- A saturated graph with no connected `s`-matching on at most `b*s`
vertices has at most `b+1` components. At most one can be smaller than `s`. -/
theorem component_count_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) (s b : ℕ) (hs : 1 ≤ s)
    (hsize : Fintype.card V ≤ b*s) (hno : ¬ HasCM G s)
    (hmax : ∀ H : SimpleGraph V, G ≤ H → ¬ HasCM H s → H = G) :
    Nat.card G.ConnectedComponent ≤ b+1 := by
  classical
  letI := Fintype.ofFinite G.ConnectedComponent
  let L : Finset G.ConnectedComponent := univ.filter (fun C => s ≤ C.supp.ncard)
  let T : Finset G.ConnectedComponent := univ.filter (fun C => C.supp.ncard < s)
  have hT : T.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro C hC D hD
    exact small_components_unique G s hno hmax C D
      (mem_filter.mp hC).2 (mem_filter.mp hD).2
  have hd : (L : Set G.ConnectedComponent).PairwiseDisjoint
      (fun C => C.supp.toFinset) := by
    intro C _ D _ hCD
    exact Set.disjoint_toFinset.mpr (G.pairwise_disjoint_supp_connectedComponent hCD)
  have hsum : (∑ C ∈ L, C.supp.ncard) ≤ Fintype.card V := by
    simp_rw [Set.ncard_eq_toFinset_card']
    rw [← Finset.card_biUnion hd]
    exact card_le_univ _
  have hmul : L.card*s ≤ Fintype.card V := by
    calc
      L.card*s = ∑ _C ∈ L, s := by simp
      _ ≤ ∑ C ∈ L, C.supp.ncard := sum_le_sum (fun C hC => (mem_filter.mp hC).2)
      _ ≤ Fintype.card V := hsum
  have hL : L.card ≤ b := by nlinarith
  have hcover : L ∪ T = Finset.univ := by
    apply Finset.ext
    intro C
    simp only [L,T,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact le_or_gt s C.supp.ncard
  have hbound : Fintype.card G.ConnectedComponent ≤ L.card+T.card := by
    rw [← card_univ,← hcover]
    exact card_union_le ..
  rw [Nat.card_eq_fintype_card]
  omega

/-- Maximality of a multicolouring gives maximality in every single colour. -/
theorem maximal_colour_of_multicolouring
    {V : Type*} (c : Fin 3 → SimpleGraph V) (s : ℕ)
    (hno : ∀ k, ¬ HasCM (c k) s)
    (hmax : ∀ D : Fin 3 → SimpleGraph V, c ≤ D →
      (∀ k, ¬ HasCM (D k) s) → D=c)
    (k : Fin 3) (H : SimpleGraph V) (hle : c k ≤ H) (hH : ¬ HasCM H s) : H=c k := by
  classical
  let D := Function.update c k H
  have hleD : c ≤ D := by
    intro j
    by_cases hj : j=k
    · subst j; simpa [D] using hle
    · simp [D,Function.update_of_ne hj]
  have hD : ∀ j, ¬ HasCM (D j) s := by
    intro j
    by_cases hj : j=k
    · subst j; simpa [D] using hH
    · simpa [D,Function.update_of_ne hj] using hno j
  have hh := congrFun (hmax D hleD hD) k
  simpa [D] using hh

end MatchingStability

#print axioms MatchingStability.component_count_le
#print axioms MatchingStability.maximal_colour_of_multicolouring
