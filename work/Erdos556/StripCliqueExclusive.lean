import StripCliqueQuantitative

/-!
Exclusive-colour versions of strip cleaning, needed when the reduced graph is
multicoloured. Applying the cleaning proof to `G \ (R ⊔ B)` records absence
of both other colours, not just the presence of the third one.
Credit: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

theorem three_colour_cover_sdiff
    {V : Type*} (R B G : SimpleGraph V) (u v : V)
    (h : R.Adj u v ∨ B.Adj u v ∨ G.Adj u v) :
    R.Adj u v ∨ B.Adj u v ∨ (G \ (R ⊔ B)).Adj u v := by
  by_cases hr : R.Adj u v
  · exact Or.inl hr
  by_cases hb : B.Adj u v
  · exact Or.inr (Or.inl hb)
  refine Or.inr (Or.inr ⟨(h.resolve_left hr).resolve_left hb, ?_⟩)
  exact fun h => h.elim hr hb

theorem strip_clique_cleanup_exclusive
    {V : Type*} [Fintype V] (R B G : SimpleGraph V)
    (X Y W : Finset V) (s : ℕ)
    (hXW : Disjoint X W) (hYW : Disjoint Y W)
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (hXs : X.card < s) (hYs : Y.card < s)
    (hcapX : 2 * s ≤ W.card + X.card)
    (hcapY : 2 * s ≤ W.card + Y.card)
    (hred : ∀ x ∈ X, ∀ w ∈ W, R.Adj x w)
    (hblue : ∀ y ∈ Y, ∀ w ∈ W, B.Adj y w)
    (hcover : ∀ u ∈ W, ∀ v ∈ W, u ≠ v →
      R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hnoR : ¬ HasCM R s) (hnoB : ¬ HasCM B s) :
    ∃ W' : Finset V, W' ⊆ W ∧
      W.card ≤ W'.card + 2 * (s - X.card - 1) + 2 * (s - Y.card - 1) ∧
      (G \ (R ⊔ B)).IsClique (W' : Set V) :=
  strip_clique_cleanup R B (G \ (R ⊔ B)) X Y W s hXW hYW hX hY hXs hYs
    hcapX hcapY hred hblue
    (fun u hu v hv hne => three_colour_cover_sdiff R B G u v (hcover u hu v hv hne))
    hnoR hnoB

theorem strip_clique_cleanup_quantitative_exclusive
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
      2 * m - 58 * h + 10 ≤ W'.card ∧ (G \ (R ⊔ B)).IsClique (W' : Set V) :=
  strip_clique_cleanup_quantitative R B (G \ (R ⊔ B)) X Y W m h hh hm hXW hYW
    hXlower hYlower hXupper hYupper hWlower hred hblue
    (fun u hu v hv hne => three_colour_cover_sdiff R B G u v (hcover u hu v hv hne))
    hnoR hnoB

#print axioms strip_clique_cleanup_exclusive
#print axioms strip_clique_cleanup_quantitative_exclusive

end MatchingStability
