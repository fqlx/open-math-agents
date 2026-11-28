import RepeatedCMDeletion
import QuantitativeBipartiteClassification
import RectangleThirdColour
import StripCliqueExclusive
import QuantitativeThreeColourCore

/-!
Quantitative finite stability for complete three-multicoloured graphs.
The proof combines independent essential-vertex deletions, the two-colour
bipartite classification, and explicit matching-based cleaning. It preserves
exclusive colours, as required when passing back from a completed reduced
multicolouring. Credit: @fqlx.
-/

open SimpleGraph

namespace MatchingStability

theorem exclusive_join_of_between_missing
    {V : Type*} (R B G : SimpleGraph V) (A D X Y : Finset V)
    (hmissing : ∀ a ∈ A, ∀ d ∈ D, ¬ G.Adj a d)
    (hjoin : ExclusiveJoin (R.between (A : Set V) (D : Set V))
      (B.between (A : Set V) (D : Set V)) X Y) :
    ∀ x ∈ X, ∀ y ∈ Y, R.Adj x y ∧ ¬ B.Adj x y ∧ ¬ G.Adj x y := by
  intro x hx y hy
  obtain ⟨⟨hR, hside⟩, hB⟩ := hjoin x hx y hy
  refine ⟨hR, fun h => hB ⟨h, hside⟩, ?_⟩
  rcases hside with ⟨hxA, hyD⟩ | ⟨hxD, hyA⟩
  · exact hmissing x hxA y hyD
  · exact fun h => hmissing y hyA x hxD h.symm

theorem quantitative_clique_core_of_strip
    {V : Type*} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V)
    (σ : Equiv.Perm (Fin 3)) (X Y W : Finset V) (m h : ℕ)
    (hh : 1 ≤ h) (hm : 1000 * h ≤ m)
    (hXY : Disjoint X Y) (hXW : Disjoint X W) (hYW : Disjoint Y W)
    (hXlower : m - 9 * h + 1 ≤ X.card)
    (hYlower : m - 9 * h + 1 ≤ Y.card)
    (hXupper : X.card ≤ m + h - 1)
    (hYupper : Y.card ≤ m + h - 1)
    (hWlower : 2 * (m - 9 * h + 1) ≤ W.card)
    (hred : ExclusiveBetween c (σ 0) X W)
    (hblue : ExclusiveBetween c (σ 1) Y W)
    (hcover : ∀ u v, u ≠ v → ∃ k, (c k).Adj u v)
    (hno : ∀ k, ¬ HasCM (c k) (m + h)) :
    Nonempty (QuantitativeCliqueCore c m h) := by
  obtain ⟨W', hW', hW'card, hclique⟩ := strip_clique_cleanup_quantitative_exclusive
    (c (σ 0)) (c (σ 1)) (c (σ 2)) X Y W m h hh hm hXW hYW
    hXlower hYlower hXupper hYupper hWlower
    (fun x hx w hw => (hred x hx w hw).1)
    (fun y hy w hw => (hblue y hy w hw).1)
    (fun u _ v _ hne => three_color_cover_permuted c σ hcover hne)
    (hno (σ 0)) (hno (σ 1))
  exact ⟨{
    colors := σ
    X := X
    Y := Y
    W := W'
    disjointXY := hXY
    disjointXW := hXW.mono_right hW'
    disjointYW := hYW.mono_right hW'
    lowerX := hXlower
    upperX := hXupper
    lowerY := hYlower
    upperY := hYupper
    lowerW := hW'card
    redXW := fun x hx w hw => hred x hx w (hW' hw)
    blueYW := fun y hy w hw => hblue y hy w (hW' hw)
    greenW := by
      intro u hu v hv hne
      have hadj := hclique hu hv hne
      apply (exclusive_permuted_iff c σ 2 u v).mp
      apply (exclusive_two_iff (fun k => c (σ k)) u v).mpr
      exact ⟨hadj.1, fun h => hadj.2 (Or.inl h), fun h => hadj.2 (Or.inr h)⟩ }⟩

theorem quantitative_complete_three_color_classification
    {V : Type*} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V)
    (m h : ℕ) (hh : 1 ≤ h) (hm : 1000 * h ≤ m)
    (hsize : Fintype.card V = 4 * m)
    (hcover : ∀ u v, u ≠ v → ∃ k, (c k).Adj u v)
    (hno : ∀ k, ¬ HasCM (c k) (m + h)) :
    Nonempty (QuantitativeFourBlockCore c m h) ∨
      Nonempty (QuantitativeCliqueCore c m h) := by
  classical
  obtain ⟨i, U, T, hUT, hUcard, hTcard, hMissing⟩ :=
    quantitative_large_missing_cut c m h hh hm hsize hcover hno
  obtain ⟨A, hAU, hAcard⟩ := Finset.exists_subset_card_eq hUcard
  obtain ⟨D, hDT, hDcard⟩ := Finset.exists_subset_card_eq hTcard
  have hAD : Disjoint A D := hUT.mono hAU hDT
  let σ := Equiv.swap i (2 : Fin 3)
  let R := c (σ 0)
  let B := c (σ 1)
  let G := c (σ 2)
  let R' := R.between (A : Set V) (D : Set V)
  let B' := B.between (A : Set V) (D : Set V)
  have hGreen : σ 2 = i := by simp [σ]
  have hGmissing : ∀ a ∈ A, ∀ d ∈ D, ¬ G.Adj a d := by
    intro a ha d hd
    simpa only [G, hGreen] using hMissing a (hAU ha) d (hDT hd)
  have hCover3 : ∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v :=
    fun _ _ hne => three_color_cover_permuted c σ hcover hne
  have hCoverRB : ∀ a ∈ A, ∀ d ∈ D, R'.Adj a d ∨ B'.Adj a d := by
    intro a ha d hd
    have hne : a ≠ d := fun he => Finset.disjoint_left.mp hAD ha (he.symm ▸ hd)
    rcases hCover3 a d hne with hr | hb | hg
    · exact Or.inl ⟨hr, Or.inl ⟨ha, hd⟩⟩
    · exact Or.inr ⟨hb, Or.inl ⟨ha, hd⟩⟩
    · exact (hGmissing a ha d hd hg).elim
  have hADset : Disjoint (A : Set V) (D : Set V) := by simpa using hAD
  have hR'no : ¬ HasCM R' (m + h) := fun h => hno (σ 0) (h.mono R.between_le)
  have hB'no : ¬ HasCM B' (m + h) := fun h => hno (σ 1) (h.mono B.between_le)
  have hLower : 2 * (m - 4 * h) + 1 - (m + h) = m - 9 * h + 1 := by omega
  have hRedTransfer : ∀ X Y, ExclusiveJoin R' B' X Y →
      ExclusiveBetween c (σ 0) X Y := by
    intro X Y hj x hx y hy
    apply (exclusive_permuted_iff c σ 0 x y).mp
    apply (exclusive_zero_iff (fun k => c (σ k)) x y).mpr
    exact exclusive_join_of_between_missing R B G A D X Y hGmissing hj x hx y hy
  have hBlueTransfer : ∀ X Y, ExclusiveJoin B' R' X Y →
      ExclusiveBetween c (σ 1) X Y := by
    intro X Y hj x hx y hy
    apply (exclusive_permuted_iff c σ 1 x y).mp
    apply (exclusive_one_iff (fun k => c (σ k)) x y).mpr
    exact exclusive_join_of_between_missing B R G A D X Y hGmissing hj x hx y hy
  rcases quantitative_bipartite_classification R' B' A D (m - 4 * h) (m + h)
      (by omega) (by omega) (by omega) hAD hAcard hDcard
      (R.between_isBipartiteWith hADset) (B.between_isBipartiteWith hADset)
      hCoverRB hR'no hB'no with hrect | hstrip
  · obtain ⟨p⟩ := hrect
    have hXlower : m - 9 * h + 1 ≤ p.X.card := by simpa only [hLower] using p.lowerX
    have hYlower : m - 9 * h + 1 ≤ p.Y.card := by simpa only [hLower] using p.lowerY
    have hRXZ := hRedTransfer p.X p.Z p.redXZ
    have hRYW := hRedTransfer p.Y p.W p.redYW
    have hBXW := hBlueTransfer p.X p.W p.blueXW
    have hBYZ := hBlueTransfer p.Y p.Z p.blueYZ
    by_cases hZlarge : 10 * h - 1 ≤ p.Z.card
    · obtain ⟨hGreenXY, hGreenZW⟩ := rectangle_third_colour_quantitative R B G
        p.X p.Y p.Z p.W m h hh hm p.disjointXY p.disjointZW p.disjointSides
        hXlower hYlower p.cardZW p.orderedZW hZlarge
        (fun x hx z hz => (hRXZ x hx z hz).1)
        (fun y hy w hw => (hRYW y hy w hw).1)
        (fun x hx w hw => (hBXW x hx w hw).1)
        (fun y hy z hz => (hBYZ y hy z hz).1)
        hCover3 (hno (σ 0)) (hno (σ 1))
      exact Or.inl ⟨{
        colors := σ
        X := p.X
        Y := p.Y
        Z := p.Z
        W := p.W
        disjointXY := p.disjointXY
        disjointZW := p.disjointZW
        disjointSides := p.disjointSides
        cardXY := p.cardXY
        cardZW := p.cardZW
        lowerX := hXlower
        upperX := p.upperX
        lowerY := hYlower
        upperY := p.upperY
        lowerZ := hZlarge
        orderedZW := p.orderedZW
        redXZ := hRXZ
        redYW := hRYW
        blueXW := hBXW
        blueYZ := hBYZ
        greenXY := by
          intro x hx y hy
          apply (exclusive_permuted_iff c σ 2 x y).mp
          exact (exclusive_two_iff (fun k => c (σ k)) x y).mpr (hGreenXY x hx y hy)
        greenZW := by
          intro z hz w hw
          apply (exclusive_permuted_iff c σ 2 z w).mp
          exact (exclusive_two_iff (fun k => c (σ k)) z w).mpr (hGreenZW z hz w hw) }⟩
    · have hWlower : 2 * (m - 9 * h + 1) ≤ p.W.card := by
        have hsum := p.cardZW
        omega
      exact Or.inr (quantitative_clique_core_of_strip c σ p.Y p.X p.W m h hh hm
        p.disjointXY.symm
        (p.disjointSides.mono Finset.subset_union_right Finset.subset_union_right)
        (p.disjointSides.mono Finset.subset_union_left Finset.subset_union_right)
        hYlower hXlower p.upperY p.upperX hWlower hRYW hBXW hcover hno)
  · obtain ⟨p⟩ := hstrip
    have hXlower : m - 9 * h + 1 ≤ p.X.card := by simpa only [hLower] using p.lowerX
    have hYlower : m - 9 * h + 1 ≤ p.Y.card := by simpa only [hLower] using p.lowerY
    have hWlower : 2 * (m - 9 * h + 1) ≤ p.W.card := by simpa only [hLower] using p.lowerW
    exact Or.inr (quantitative_clique_core_of_strip c σ p.X p.Y p.W m h hh hm
      p.disjointXY p.disjointXW p.disjointYW hXlower hYlower p.upperX p.upperY
      hWlower (hRedTransfer p.X p.W p.redXW) (hBlueTransfer p.Y p.W p.blueYW) hcover hno)

#print axioms exclusive_join_of_between_missing
#print axioms quantitative_clique_core_of_strip
#print axioms quantitative_complete_three_color_classification

end MatchingStability
