import BipartiteConnectedMatching
import BipartiteComponentRectangle
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
The finite two-color bipartite classification underlying Letzter's Lemma 5.2.
This file keeps the graph-theoretic matching assertions explicit. Credit: @fqlx.
-/

open SimpleGraph

namespace MatchingStability

theorem bipartite_strip_of_ordinary_matching_bound
    {V : Type*} [Fintype V] [DecidableEq V] (R B : SimpleGraph V) (A D : Finset V) (m : ℕ)
    (hd : Disjoint A D) (hA : A.card = 2 * m) (hD : D.card = 2 * m + 1)
    (hcover : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d ∨ B.Adj a d)
    (hR : ∀ M : R.Subgraph, M.IsMatching → M.verts.ncard < 2 * (m + 1))
    (hB : ¬ HasCM B (m + 1)) :
    ∃ X Y : Finset V, Disjoint X Y ∧ X ∪ Y = A ∧
      X.card = m ∧ Y.card = m ∧
      (∀ x ∈ X, ∀ d ∈ D, R.Adj x d ∧ ¬ B.Adj x d) ∧
      (∀ y ∈ Y, ∀ d ∈ D, B.Adj y d ∧ ¬ R.Adj y d) := by
  classical
  obtain ⟨X, hXA, E, hED, hXE, hRedCover⟩ := bipartite_vertex_cover R A D hd (m + 1) hR
  have hXle : X.card ≤ m := by omega
  have hEle : E.card ≤ m := by omega
  have hDminus : m + 1 ≤ (D \ E).card := by
    rw [Finset.card_sdiff_of_subset hED]
    omega
  have hBlueMinus : ∀ a ∈ A \ X, ∀ d ∈ D \ E, B.Adj a d := by
    intro a ha d hd'
    have ha' := Finset.mem_sdiff.mp ha
    have hd'' := Finset.mem_sdiff.mp hd'
    apply (hcover a ha'.1 d hd''.1).resolve_left
    intro h
    rcases hRedCover a ha'.1 d hd''.1 h with hx | he
    · exact ha'.2 hx
    · exact hd''.2 he
  have hAminus : (A \ X).card ≤ m := by
    by_contra! hbig
    exact hB (HasCM.of_complete_join B (A \ X) (D \ E) (m + 1)
      (hd.mono Finset.sdiff_subset Finset.sdiff_subset) (by omega) hDminus hBlueMinus)
  have hcardX : X.card = m := by
    have hh := Finset.card_sdiff_of_subset hXA
    have hx := Finset.card_le_card hXA
    omega
  have hEempty : E = ∅ := Finset.card_eq_zero.mp (by omega)
  let Y := A \ X
  have hYcard : Y.card = m := by
    dsimp [Y]
    rw [Finset.card_sdiff_of_subset hXA]
    omega
  have hBlue : ∀ y ∈ Y, ∀ d ∈ D, B.Adj y d ∧ ¬ R.Adj y d := by
    intro y hy d hd'
    have hy' := Finset.mem_sdiff.mp hy
    have hnot : ¬ R.Adj y d := by
      intro h
      rcases hRedCover y hy'.1 d hd' h with hx | he
      · exact hy'.2 hx
      · simpa [hEempty] using he
    exact ⟨(hcover y hy'.1 d hd').resolve_left hnot, hnot⟩
  have hRed : ∀ x ∈ X, ∀ d ∈ D, R.Adj x d ∧ ¬ B.Adj x d := by
    intro x hx d hd'
    have hxA := hXA hx
    have hnot : ¬ B.Adj x d := by
      intro h
      apply hB
      exact HasCM.of_complete_join_and_extra_edge B Y D m
        (hd.mono Finset.sdiff_subset Finset.Subset.rfl) hYcard.ge (by omega)
        (fun y hy d hd' => (hBlue y hy d hd').1) x d
        (by simpa [Y, hx] using hx) (fun hxD => Finset.disjoint_left.mp hd hxA hxD) hd' h
    exact ⟨(hcover x hxA d hd').resolve_right hnot, hnot⟩
  refine ⟨X, Y, ?_, ?_, hcardX, hYcard, hRed, hBlue⟩
  · exact disjoint_sdiff_self_right
  · exact Finset.union_sdiff_of_subset hXA

theorem bipartite_components_dichotomy
    {V : Type*} (G : SimpleGraph V) (A D : Finset V) (v₀ : V)
    (hbip : G.IsBipartiteWith (A : Set V) (D : Set V)) :
    (∃ C : G.ConnectedComponent, ∀ u v, G.Adj u v → u ∈ C.supp) ∨
    (∃ a₀ ∈ A, ∃ d₀ ∈ D, ∃ a₁ ∈ A, ∃ d₁ ∈ D,
      G.Adj a₀ d₀ ∧ G.Adj a₁ d₁ ∧
      G.connectedComponentMk a₀ ≠ G.connectedComponentMk a₁) := by
  classical
  by_cases hex : ∃ a ∈ A, ∃ d ∈ D, G.Adj a d
  · obtain ⟨a, ha, d, hd, had⟩ := hex
    by_cases hall : ∀ x ∈ A, ∀ y ∈ D, G.Adj x y →
        G.connectedComponentMk x = G.connectedComponentMk a
    · refine Or.inl ⟨G.connectedComponentMk a, ?_⟩
      intro u v huv
      rcases hbip.mem_of_adj huv with h | h
      · exact hall u h.1 v h.2 huv
      · exact (ConnectedComponent.sound huv.reachable).trans (hall v h.2 u h.1 huv.symm)
    · push_neg at hall
      obtain ⟨a', ha', d', hd', had', hne⟩ := hall
      exact Or.inr ⟨a, ha, d, hd, a', ha', d', hd', had, had', hne.symm⟩
  · refine Or.inl ⟨G.connectedComponentMk v₀, ?_⟩
    intro u v huv
    exfalso
    rcases hbip.mem_of_adj huv with h | h
    · exact hex ⟨u, h.1, v, h.2, huv⟩
    · exact hex ⟨v, h.2, u, h.1, huv.symm⟩

theorem edge_of_component_ne
    {V : Type*} {R B : SimpleGraph V} {u v : V}
    (hcover : R.Adj u v ∨ B.Adj u v)
    (hne : B.connectedComponentMk u ≠ B.connectedComponentMk v) :
    R.Adj u v ∧ ¬ B.Adj u v := by
  have hnot : ¬ B.Adj u v := fun h => hne (ConnectedComponent.sound h.reachable)
  exact ⟨hcover.resolve_right hnot, hnot⟩

theorem bipartite_rectangle_of_component_witnesses
    {V : Type*} [Fintype V] [DecidableEq V] (R B : SimpleGraph V) (A D : Finset V) (m : ℕ)
    (hd : Disjoint A D) (hA : A.card = 2 * m) (hD : D.card = 2 * m + 1)
    (hcover : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d ∨ B.Adj a d)
    (hR : ¬ HasCM R (m + 1)) (hB : ¬ HasCM B (m + 1))
    (a₀ a₁ d₀ d₁ : V) (ha₀ : a₀ ∈ A) (ha₁ : a₁ ∈ A)
    (hd₀ : d₀ ∈ D) (hd₁ : d₁ ∈ D)
    (hb₀ : B.Adj a₀ d₀) (hb₁ : B.Adj a₁ d₁)
    (hbne : B.connectedComponentMk a₀ ≠ B.connectedComponentMk a₁)
    (hrvary : ∃ a ∈ A, ∃ a' ∈ A, R.connectedComponentMk a ≠ R.connectedComponentMk a') :
    ∃ X Y Z W : Finset V, Disjoint X Y ∧ X ∪ Y = A ∧
      Disjoint Z W ∧ Z ∪ W = D ∧ X.card = m ∧ Y.card = m ∧
      (∀ x ∈ X, ∀ z ∈ Z, R.Adj x z ∧ ¬ B.Adj x z) ∧
      (∀ y ∈ Y, ∀ w ∈ W, R.Adj y w ∧ ¬ B.Adj y w) ∧
      (∀ x ∈ X, ∀ w ∈ W, B.Adj x w ∧ ¬ R.Adj x w) ∧
      (∀ y ∈ Y, ∀ z ∈ Z, B.Adj y z ∧ ¬ R.Adj y z) := by
  classical
  have hc : ∀ a : A, ∀ d : D,
      R.connectedComponentMk a = R.connectedComponentMk d ∨
      B.connectedComponentMk a = B.connectedComponentMk d := by
    intro a d
    rcases hcover a a.property d d.property with h | h
    · exact Or.inl (ConnectedComponent.sound h.reachable)
    · exact Or.inr (ConnectedComponent.sound h.reachable)
  obtain ⟨hrne, hLeft, hRight⟩ := bipartite_component_rectangle
    (fun a : A => R.connectedComponentMk a) (fun d : D => R.connectedComponentMk d)
    (fun a : A => B.connectedComponentMk a) (fun d : D => B.connectedComponentMk d)
    hc ⟨a₀, ha₀⟩ ⟨a₁, ha₁⟩ ⟨d₀, hd₀⟩ ⟨d₁, hd₁⟩
    (ConnectedComponent.sound hb₀.reachable) (ConnectedComponent.sound hb₁.reachable) hbne
    (by obtain ⟨a, ha, a', ha', h⟩ := hrvary; exact ⟨⟨a, ha⟩, ⟨a', ha'⟩, h⟩)
  let X := A.filter (fun x => B.connectedComponentMk x = B.connectedComponentMk a₀)
  let Y := A \ X
  let W := D.filter (fun x => B.connectedComponentMk x = B.connectedComponentMk a₀)
  let Z := D \ W
  have hXA : X ⊆ A := Finset.filter_subset _ _
  have hYA : Y ⊆ A := Finset.sdiff_subset
  have hWD : W ⊆ D := Finset.filter_subset _ _
  have hZD : Z ⊆ D := Finset.sdiff_subset
  have hXlabels : ∀ x ∈ X, R.connectedComponentMk x = R.connectedComponentMk a₀ ∧
      B.connectedComponentMk x = B.connectedComponentMk a₀ := by
    intro x hx
    rcases hLeft ⟨x, hXA hx⟩ with h | h
    · exact h
    · exact (hbne ((Finset.mem_filter.mp hx).2.symm.trans h.2)).elim
  have hYlabels : ∀ y ∈ Y, R.connectedComponentMk y = R.connectedComponentMk a₁ ∧
      B.connectedComponentMk y = B.connectedComponentMk a₁ := by
    intro y hy
    rcases hLeft ⟨y, hYA hy⟩ with h | h
    · exact ((Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hYA hy, h.2⟩)).elim
    · exact h
  have hWlabels : ∀ w ∈ W, R.connectedComponentMk w = R.connectedComponentMk a₁ ∧
      B.connectedComponentMk w = B.connectedComponentMk a₀ := by
    intro w hw
    rcases hRight ⟨w, hWD hw⟩ with h | h
    · exact h
    · exact (hbne ((Finset.mem_filter.mp hw).2.symm.trans h.2)).elim
  have hZlabels : ∀ z ∈ Z, R.connectedComponentMk z = R.connectedComponentMk a₀ ∧
      B.connectedComponentMk z = B.connectedComponentMk a₁ := by
    intro z hz
    rcases hRight ⟨z, hZD hz⟩ with h | h
    · exact ((Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨hZD hz, h.2⟩)).elim
    · exact h
  have hRXZ : ∀ x ∈ X, ∀ z ∈ Z, R.Adj x z ∧ ¬ B.Adj x z := by
    intro x hx z hz
    apply edge_of_component_ne (hcover x (hXA hx) z (hZD hz))
    rw [(hXlabels x hx).2, (hZlabels z hz).2]
    exact hbne
  have hRYW : ∀ y ∈ Y, ∀ w ∈ W, R.Adj y w ∧ ¬ B.Adj y w := by
    intro y hy w hw
    apply edge_of_component_ne (hcover y (hYA hy) w (hWD hw))
    rw [(hYlabels y hy).2, (hWlabels w hw).2]
    exact hbne.symm
  have hBXW : ∀ x ∈ X, ∀ w ∈ W, B.Adj x w ∧ ¬ R.Adj x w := by
    intro x hx w hw
    apply edge_of_component_ne (hcover x (hXA hx) w (hWD hw)).symm
    rw [(hXlabels x hx).1, (hWlabels w hw).1]
    exact hrne
  have hBYZ : ∀ y ∈ Y, ∀ z ∈ Z, B.Adj y z ∧ ¬ R.Adj y z := by
    intro y hy z hz
    apply edge_of_component_ne (hcover y (hYA hy) z (hZD hz)).symm
    rw [(hYlabels y hy).1, (hZlabels z hz).1]
    exact hrne.symm
  have hXYcard : X.card + Y.card = 2 * m := by
    have hh := Finset.card_sdiff_of_subset hXA
    have hx := Finset.card_le_card hXA
    change X.card + (A \ X).card = 2 * m
    omega
  have hZWcard : Z.card + W.card = 2 * m + 1 := by
    have hh := Finset.card_sdiff_of_subset hWD
    have hw := Finset.card_le_card hWD
    change (D \ W).card + W.card = 2 * m + 1
    omega
  have hcards : X.card = m ∧ Y.card = m := by
    by_cases hw : m + 1 ≤ W.card
    · have hx : X.card ≤ m := by
        by_contra! hbig
        exact hB (HasCM.of_complete_join B X W (m + 1) (hd.mono hXA hWD)
          (by omega) hw (fun x hx w hw => (hBXW x hx w hw).1))
      have hy : Y.card ≤ m := by
        by_contra! hbig
        exact hR (HasCM.of_complete_join R Y W (m + 1) (hd.mono hYA hWD)
          (by omega) hw (fun y hy w hw => (hRYW y hy w hw).1))
      omega
    · have hz : m + 1 ≤ Z.card := by omega
      have hx : X.card ≤ m := by
        by_contra! hbig
        exact hR (HasCM.of_complete_join R X Z (m + 1) (hd.mono hXA hZD)
          (by omega) hz (fun x hx z hz => (hRXZ x hx z hz).1))
      have hy : Y.card ≤ m := by
        by_contra! hbig
        exact hB (HasCM.of_complete_join B Y Z (m + 1) (hd.mono hYA hZD)
          (by omega) hz (fun y hy z hz => (hBYZ y hy z hz).1))
      omega
  exact ⟨X, Y, Z, W, disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hXA,
    disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hWD,
    hcards.1, hcards.2, hRXZ, hRYW, hBXW, hBYZ⟩

theorem bipartite_two_color_exact
    {V : Type*} [Fintype V] [DecidableEq V] (R B : SimpleGraph V) (A D : Finset V) (m : ℕ)
    (hd : Disjoint A D) (hA : A.card = 2 * m) (hD : D.card = 2 * m + 1)
    (hRbip : R.IsBipartiteWith (A : Set V) (D : Set V))
    (hBbip : B.IsBipartiteWith (A : Set V) (D : Set V))
    (hcover : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d ∨ B.Adj a d)
    (hR : ¬ HasCM R (m + 1)) (hB : ¬ HasCM B (m + 1)) :
    ∃ X Y Z W : Finset V, Disjoint X Y ∧ X ∪ Y = A ∧
      Disjoint Z W ∧ Z ∪ W = D ∧ X.card = m ∧ Y.card = m ∧ Z.card ≤ m ∧
      (∀ x ∈ X, ∀ z ∈ Z, R.Adj x z ∧ ¬ B.Adj x z) ∧
      (∀ y ∈ Y, ∀ w ∈ W, R.Adj y w ∧ ¬ B.Adj y w) ∧
      (∀ x ∈ X, ∀ w ∈ W, B.Adj x w ∧ ¬ R.Adj x w) ∧
      (∀ y ∈ Y, ∀ z ∈ Z, B.Adj y z ∧ ¬ R.Adj y z) := by
  classical
  obtain ⟨v₀, _⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
  have hrect : ∃ X Y Z W : Finset V, Disjoint X Y ∧ X ∪ Y = A ∧
      Disjoint Z W ∧ Z ∪ W = D ∧ X.card = m ∧ Y.card = m ∧
      (∀ x ∈ X, ∀ z ∈ Z, R.Adj x z ∧ ¬ B.Adj x z) ∧
      (∀ y ∈ Y, ∀ w ∈ W, R.Adj y w ∧ ¬ B.Adj y w) ∧
      (∀ x ∈ X, ∀ w ∈ W, B.Adj x w ∧ ¬ R.Adj x w) ∧
      (∀ y ∈ Y, ∀ z ∈ Z, B.Adj y z ∧ ¬ R.Adj y z) := by
    rcases bipartite_components_dichotomy R A D v₀ hRbip with hOneR | hTwoR
    · obtain ⟨C, hC⟩ := hOneR
      obtain ⟨X, Y, hXY, hUnion, hXcard, hYcard, hRed, hBlue⟩ :=
        bipartite_strip_of_ordinary_matching_bound R B A D m hd hA hD hcover
          (matching_bound_of_edges_in_one_component (m + 1) hR C hC) hB
      refine ⟨Y, X, ∅, D, hXY.symm, by simpa [Finset.union_comm] using hUnion,
        by simp, by simp, hYcard, hXcard, ?_, hRed, hBlue, ?_⟩ <;> simp
    · rcases bipartite_components_dichotomy B A D v₀ hBbip with hOneB | hTwoB
      · obtain ⟨C, hC⟩ := hOneB
        obtain ⟨X, Y, hXY, hUnion, hXcard, hYcard, hBlue, hRed⟩ :=
          bipartite_strip_of_ordinary_matching_bound B R A D m hd hA hD
            (fun a ha d hd => (hcover a ha d hd).symm)
            (matching_bound_of_edges_in_one_component (m + 1) hB C hC) hR
        refine ⟨X, Y, ∅, D, hXY, hUnion, by simp, by simp,
          hXcard, hYcard, ?_, hRed, hBlue, ?_⟩ <;> simp
      · obtain ⟨r₀, hr₀, _, _, r₁, hr₁, _, _, _, _, hrne⟩ := hTwoR
        obtain ⟨a₀, ha₀, d₀, hd₀, a₁, ha₁, d₁, hd₁, hb₀, hb₁, hbne⟩ := hTwoB
        exact bipartite_rectangle_of_component_witnesses R B A D m hd hA hD hcover hR hB
          a₀ a₁ d₀ d₁ ha₀ ha₁ hd₀ hd₁ hb₀ hb₁ hbne ⟨r₀, hr₀, r₁, hr₁, hrne⟩
  obtain ⟨X, Y, Z, W, hXY, hXYunion, hZW, hZWunion, hXcard, hYcard,
    hRXZ, hRYW, hBXW, hBYZ⟩ := hrect
  by_cases hZ : Z.card ≤ m
  · exact ⟨X, Y, Z, W, hXY, hXYunion, hZW, hZWunion, hXcard, hYcard,
      hZ, hRXZ, hRYW, hBXW, hBYZ⟩
  · have hW : W.card ≤ m := by
      have hh := Finset.card_union_of_disjoint hZW
      rw [hZWunion, hD] at hh
      omega
    exact ⟨Y, X, W, Z, hXY.symm, by simpa [Finset.union_comm] using hXYunion,
      hZW.symm, by simpa [Finset.union_comm] using hZWunion, hYcard, hXcard,
      hW, hRYW, hRXZ, hBYZ, hBXW⟩

#print axioms bipartite_strip_of_ordinary_matching_bound
#print axioms bipartite_components_dichotomy
#print axioms bipartite_rectangle_of_component_witnesses
#print axioms bipartite_two_color_exact

end MatchingStability
