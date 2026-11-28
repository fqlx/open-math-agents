import FourCoreExtremal
import CliqueExtremalEC2
import QuantitativeCompleteClassification

/-!
Quantitative finite three-colour stability with explicit exclusive-density
bounds and colour permutations. This completes the finite-regime conversion;
regularity and the cycle embedding are separate host-graph steps.
Credit: @fqlx.
-/

open SimpleGraph Finset

namespace MatchingStability

theorem QuantitativeFourBlockCore.toEC2_of_smallZ
    {V : Type*} [Fintype V] [DecidableEq V]
    {c : Fin 3 → SimpleGraph V} {m h : ℕ} {α μ δ : ℝ}
    (p : QuantitativeFourBlockCore c m h) (a : RegimeParameters m h α μ δ)
    (hV : Fintype.card V = 4 * m)
    (hcover : ∀ u v : V, u ≠ v → ∃ k, (c k).Adj u v)
    (hno : ∀ k, ¬ HasCM (c k) (m + h))
    (hZ : (p.Z.card : ℝ) ≤ α / 100 * m) : FiniteEC2 c m α := by
  obtain ⟨W',hW'W,hsize,hclique⟩ := p.smallZ_exclusive_clique a hcover hno hZ
  exact finite_ec2_of_weak_clique_core c a hV p.colors p.Y p.X W'
    p.disjointXY.symm
    ((p.disjointSides.mono subset_union_right subset_union_right).mono_right hW'W)
    ((p.disjointSides.mono subset_union_left subset_union_right).mono_right hW'W)
    p.lowerY p.lowerX hsize
    (fun y hy w hw => p.redYW y hy w (hW'W hw))
    (fun x hx w hw => p.blueXW x hx w (hW'W hw)) hclique

theorem quantitative_finite_stability_of_noCM
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) {m h : ℕ} {α μ δ : ℝ}
    (a : RegimeParameters m h α μ δ) (hV : Fintype.card V = 4 * m)
    (hcover : ∀ u v : V, u ≠ v → ∃ k, (c k).Adj u v)
    (hno : ∀ k, ¬ HasCM (c k) (m + h)) :
    FiniteEC1 c m α ∨ FiniteEC2 c m α ∨ StrongFiniteEC3 c m μ δ := by
  classical
  rcases quantitative_complete_three_color_classification c m h a.positiveH a.largeM hV
      hcover hno with hp | hq
  · obtain ⟨p⟩ := hp
    by_cases hZlarge : (1 - α / 100) * m ≤ (p.Z.card : ℝ)
    · exact Or.inl (p.toEC1 a hV hZlarge)
    · by_cases hZsmall : (p.Z.card : ℝ) ≤ α / 100 * m
      · exact Or.inr (Or.inl (p.toEC2_of_smallZ a hV hcover hno hZsmall))
      · exact Or.inr (Or.inr (p.toStrongEC3 a hV (le_of_not_ge hZsmall)
          (le_of_not_ge hZlarge)))
  · obtain ⟨q⟩ := hq
    exact Or.inr (Or.inl (q.toEC2 a hV))

/-- Every complete three-multicolouring has the specified large connected
matching or one of the three exclusive extremal partitions. -/
theorem quantitative_finite_stability
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) {m h : ℕ} {α μ δ : ℝ}
    (a : RegimeParameters m h α μ δ) (hV : Fintype.card V = 4 * m)
    (hcover : ∀ u v : V, u ≠ v → ∃ k, (c k).Adj u v) :
    (∃ k, HasCM (c k) (m + h)) ∨
      FiniteEC1 c m α ∨ FiniteEC2 c m α ∨ StrongFiniteEC3 c m μ δ := by
  classical
  by_cases hCM : ∃ k, HasCM (c k) (m + h)
  · exact Or.inl hCM
  · exact Or.inr (quantitative_finite_stability_of_noCM c a hV hcover
      (fun k hk => hCM ⟨k,hk⟩))

#print axioms QuantitativeFourBlockCore.toEC2_of_smallZ
#print axioms quantitative_finite_stability_of_noCM
#print axioms quantitative_finite_stability

end MatchingStability
