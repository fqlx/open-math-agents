import QuantitativeBipartiteCore
import BipartiteMatchingAppend

/-!
The two König-cover argument for a quantitative bipartite strip. The coupled
cover bounds preserve the large right class: its size is at least twice the
lower bound on either left class. New proofs: @fqlx.
-/

open SimpleGraph Finset

namespace MatchingStability

theorem quantitative_strip_of_oriented_cover
    {V : Type*} [Fintype V] [DecidableEq V] (R B : SimpleGraph V)
    (A D X E : Finset V) (r s : ℕ)
    (hr : 1 ≤ r) (hrs : r < s) (hcap : 3*s ≤ 4*r+2)
    (hd : Disjoint A D) (hA : A.card=2*r) (hD : D.card=2*r)
    (hXA : X ⊆ A) (hED : E ⊆ D)
    (hcover : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d ∨ B.Adj a d)
    (hRedCover : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d → a ∈ X ∨ d ∈ E)
    (hfirstSize : X.card+E.card < s) (hlarge : 2*r+1-s ≤ X.card)
    (hB : ¬ HasCM B s) : Nonempty (QuantitativeStrip R B r s) := by
  classical
  let Y := A\X
  let D₀ := D\E
  have hXle := card_le_card hXA
  have hEle := card_le_card hED
  have hYcard : Y.card=A.card-X.card := card_sdiff_of_subset hXA
  have hD₀card : D₀.card=D.card-E.card := card_sdiff_of_subset hED
  have hYlow : 2*r+1-s ≤ Y.card := by omega
  have hYhigh : Y.card < s := by omega
  have hYpos : Y.Nonempty := card_pos.mp (by omega)
  have hD₀large : s ≤ D₀.card := by omega
  have hXY : Disjoint X Y := disjoint_sdiff_self_right
  have hXD₀ : Disjoint X D₀ := hd.mono hXA sdiff_subset
  have hYD₀ : Disjoint Y D₀ := hd.mono sdiff_subset sdiff_subset
  have hBlue : ExclusiveJoin B R Y D₀ := by
    intro y hy d hd'
    have hy' := mem_sdiff.mp hy
    have hd'' := mem_sdiff.mp hd'
    have hnot : ¬ R.Adj y d := by
      intro h
      rcases hRedCover y hy'.1 d hd''.1 h with hx | he
      · exact hy'.2 hx
      · exact hd''.2 he
    exact ⟨(hcover y hy'.1 d hd''.1).resolve_left hnot,hnot⟩
  obtain ⟨P,hPX,Q,hQD₀,hsecondSize,hBlueCover⟩ :=
    cover_extra_edges_beside_complete_join B X Y D₀ s hXY hXD₀ hYD₀
      hYpos hYhigh hD₀large (fun y hy d hd => (hBlue y hy d hd).1) hB
  let X' := X\P
  let W := D₀\Q
  have hPle := card_le_card hPX
  have hQle := card_le_card hQD₀
  have hX'card : X'.card=X.card-P.card := card_sdiff_of_subset hPX
  have hWcard : W.card=D₀.card-Q.card := card_sdiff_of_subset hQD₀
  have hX'low : 2*r+1-s ≤ X'.card := by omega
  have hWhigh : 2*(2*r+1-s) ≤ W.card := by omega
  have hRed : ExclusiveJoin R B X' W := by
    intro x hx w hw
    have hx' := mem_sdiff.mp hx
    have hw' := mem_sdiff.mp hw
    have hnot : ¬ B.Adj x w := by
      intro h
      rcases hBlueCover x hx'.1 w hw'.1 h with hp | hq
      · exact hx'.2 hp
      · exact hw'.2 hq
    exact ⟨(hcover x (hXA hx'.1) w (mem_sdiff.mp hw'.1).1).resolve_right hnot,hnot⟩
  exact ⟨{
    X := X'
    Y := Y
    W := W
    disjointXY := hXY.mono_left sdiff_subset
    disjointXW := hXD₀.mono sdiff_subset sdiff_subset
    disjointYW := hYD₀.mono_right sdiff_subset
    lowerX := hX'low
    upperX := by omega
    lowerY := hYlow
    upperY := by omega
    lowerW := hWhigh
    redXW := hRed
    blueYW := fun y hy w hw => hBlue y hy w (mem_sdiff.mp hw).1 }⟩

/-- If all red matchings are small, two applications of König's theorem
produce the quantitative red/blue strip. -/
theorem quantitative_strip_of_ordinary_matching_bound
    {V : Type*} [Fintype V] [DecidableEq V] (R B : SimpleGraph V)
    (A D : Finset V) (r s : ℕ)
    (hr : 1 ≤ r) (hrs : r < s) (hcap : 3*s ≤ 4*r+2)
    (hd : Disjoint A D) (hA : A.card=2*r) (hD : D.card=2*r)
    (hcover : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d ∨ B.Adj a d)
    (hR : ∀ M : R.Subgraph, M.IsMatching → M.verts.ncard < 2*s)
    (hB : ¬ HasCM B s) : Nonempty (QuantitativeStrip R B r s) := by
  classical
  obtain ⟨X,hXA,E,hED,hsize,hRedCover⟩ := bipartite_vertex_cover R A D hd s hR
  by_cases hlarge : 2*r+1-s ≤ X.card
  · exact quantitative_strip_of_oriented_cover R B A D X E r s hr hrs hcap hd hA hD
      hXA hED hcover hRedCover hsize hlarge hB
  · have hElarge : 2*r+1-s ≤ E.card := by
      by_contra hn
      have hXle := card_le_card hXA
      have hEle := card_le_card hED
      have hAXcard := card_sdiff_of_subset hXA
      have hDEcard := card_sdiff_of_subset hED
      apply hB
      apply HasCM.of_complete_join B (A\X) (D\E) s
        (hd.mono sdiff_subset sdiff_subset) (by omega) (by omega)
      intro a ha d hd'
      have ha' := mem_sdiff.mp ha
      have hd'' := mem_sdiff.mp hd'
      apply (hcover a ha'.1 d hd''.1).resolve_left
      intro h
      rcases hRedCover a ha'.1 d hd''.1 h with hx | he
      · exact ha'.2 hx
      · exact hd''.2 he
    apply quantitative_strip_of_oriented_cover R B D A E X r s hr hrs hcap
      hd.symm hD hA hED hXA
    · intro d hd' a ha
      exact (hcover a ha d hd').imp Adj.symm Adj.symm
    · intro d hd' a ha h
      exact (hRedCover a ha d hd' h.symm).symm
    · omega
    · exact hElarge
    · exact hB

end MatchingStability

#print axioms MatchingStability.quantitative_strip_of_oriented_cover
#print axioms MatchingStability.quantitative_strip_of_ordinary_matching_bound
