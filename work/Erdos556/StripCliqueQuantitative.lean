import StripCliqueCleanup

/-!
The numerical strip-cleaning bound used in the finite stability theorem.
Credit: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

/-- At the stability scale `s = m + h`, strip cleaning loses at most
`40h - 8` vertices and leaves a clique on at least `2m - 58h + 10` vertices. -/
theorem strip_clique_cleanup_quantitative
    {V : Type*} [Fintype V] (R B G : SimpleGraph V)
    (X Y W : Finset V) (m h : ℕ) (hh : 1 ≤ h) (hm : 1000 * h ≤ m)
    (hXW : Disjoint X W) (hYW : Disjoint Y W)
    (hXlower : m - 9 * h + 1 ≤ X.card)
    (hYlower : m - 9 * h + 1 ≤ Y.card)
    (hXupper : X.card ≤ m + h - 1)
    (hYupper : Y.card ≤ m + h - 1)
    (hWlower : 2 * (m - 9 * h + 1) ≤ W.card)
    (hred : ∀ x ∈ X, ∀ w ∈ W, R.Adj x w)
    (hblue : ∀ y ∈ Y, ∀ w ∈ W, B.Adj y w)
    (hcover : ∀ u ∈ W, ∀ v ∈ W, u ≠ v →
      R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hnoR : ¬ HasCM R (m + h)) (hnoB : ¬ HasCM B (m + h)) :
    ∃ W' : Finset V, W' ⊆ W ∧
      2 * m - 58 * h + 10 ≤ W'.card ∧ G.IsClique (W' : Set V) := by
  obtain ⟨W', hW'W, hloss, hclique⟩ := strip_clique_cleanup R B G X Y W (m + h)
    hXW hYW (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
    (by omega) (by omega) (by omega) (by omega)
    hred hblue hcover hnoR hnoB
  refine ⟨W', hW'W, ?_, hclique⟩
  omega

#print axioms strip_clique_cleanup_quantitative

end MatchingStability
