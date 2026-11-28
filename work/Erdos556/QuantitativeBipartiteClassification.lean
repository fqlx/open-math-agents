import QuantitativeBipartiteStrip

/-!
Quantitative two-colour bipartite classification: an exact nonempty rectangle
or a large exclusive red/blue strip. The label split reuses the proved
BipartiteExactClassification argument; the quantitative normalization and
double-cover branch are new. Credit: @fqlx.
-/

open SimpleGraph Finset

namespace MatchingStability

theorem two_colour_rectangle_of_component_witnesses
    {V : Type*} [Fintype V] [DecidableEq V] (R B : SimpleGraph V)
    (A D : Finset V) (r : ℕ)
    (hd : Disjoint A D) (hA : A.card=2*r) (hD : D.card=2*r)
    (hcover : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d ∨ B.Adj a d)
    (a₀ a₁ d₀ d₁ : V) (ha₀ : a₀ ∈ A) (ha₁ : a₁ ∈ A)
    (hd₀ : d₀ ∈ D) (hd₁ : d₁ ∈ D)
    (hb₀ : B.Adj a₀ d₀) (hb₁ : B.Adj a₁ d₁)
    (hbne : B.connectedComponentMk a₀ ≠ B.connectedComponentMk a₁)
    (hrvary : ∃ a ∈ A, ∃ a' ∈ A,
      R.connectedComponentMk a ≠ R.connectedComponentMk a') :
    Nonempty (TwoColourRectangle R B r) := by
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
  exact ⟨{
    X := X
    Y := Y
    Z := Z
    W := W
    disjointXY := disjoint_sdiff_self_right
    disjointZW := disjoint_sdiff_self_left
    disjointSides := by
      change Disjoint (X∪(A\X)) ((D\W)∪W)
      rw [union_sdiff_of_subset hXA,sdiff_union_of_subset hWD]
      exact hd
    cardXY := by
      have hh := card_sdiff_of_subset hXA
      have hx := card_le_card hXA
      change X.card+(A\X).card=2*r
      omega
    cardZW := by
      have hh := card_sdiff_of_subset hWD
      have hw := card_le_card hWD
      change (D\W).card+W.card=2*r
      omega
    nonemptyX := ⟨a₀,mem_filter.mpr ⟨ha₀,rfl⟩⟩
    nonemptyY := ⟨a₁,mem_sdiff.mpr ⟨ha₁,fun hx => hbne (mem_filter.mp hx).2.symm⟩⟩
    nonemptyZ := ⟨d₁,mem_sdiff.mpr ⟨hd₁,fun hw => hbne
      ((mem_filter.mp hw).2.symm.trans (ConnectedComponent.sound hb₁.reachable).symm)⟩⟩
    nonemptyW := ⟨d₀,mem_filter.mpr ⟨hd₀,(ConnectedComponent.sound hb₀.reachable).symm⟩⟩
    redXZ := hRXZ
    redYW := hRYW
    blueXW := hBXW
    blueYZ := hBYZ }⟩

/-- Two-colour stability on a complete balanced bipartite graph.  The
matching threshold is slightly larger than half a side; all conclusions
retain exclusive colours, even when the input is a multicolouring. -/
theorem quantitative_bipartite_classification
    {V : Type*} [Fintype V] [DecidableEq V] (R B : SimpleGraph V)
    (A D : Finset V) (r s : ℕ)
    (hr : 1 ≤ r) (hrs : r < s) (hcap : 3*s ≤ 4*r+2)
    (hd : Disjoint A D) (hA : A.card=2*r) (hD : D.card=2*r)
    (hRbip : R.IsBipartiteWith (A : Set V) (D : Set V))
    (hBbip : B.IsBipartiteWith (A : Set V) (D : Set V))
    (hcover : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d ∨ B.Adj a d)
    (hR : ¬ HasCM R s) (hB : ¬ HasCM B s) :
    Nonempty (QuantitativeRectangle R B r s) ∨
      Nonempty (QuantitativeStrip R B r s) := by
  classical
  obtain ⟨v₀,_⟩ := card_pos.mp (by omega : 0 < D.card)
  rcases bipartite_components_dichotomy R A D v₀ hRbip with hOneR | hTwoR
  · obtain ⟨C,hC⟩ := hOneR
    exact Or.inr (quantitative_strip_of_ordinary_matching_bound R B A D r s hr hrs hcap
      hd hA hD hcover (matching_bound_of_edges_in_one_component s hR C hC) hB)
  · rcases bipartite_components_dichotomy B A D v₀ hBbip with hOneB | hTwoB
    · obtain ⟨C,hC⟩ := hOneB
      obtain ⟨p⟩ := quantitative_strip_of_ordinary_matching_bound B R A D r s hr hrs hcap
        hd hA hD (fun a ha d hd => (hcover a ha d hd).symm)
        (matching_bound_of_edges_in_one_component s hB C hC) hR
      exact Or.inr ⟨p.swapColours⟩
    · obtain ⟨a₀,ha₀,d₀,hd₀,a₁,ha₁,d₁,hd₁,hb₀,hb₁,hbne⟩ := hTwoB
      obtain ⟨a,ha,d,hd',a',ha',d',hd'',_,_,hrne⟩ := hTwoR
      obtain ⟨p⟩ := two_colour_rectangle_of_component_witnesses R B A D r hd hA hD hcover
        a₀ a₁ d₀ d₁ ha₀ ha₁ hd₀ hd₁ hb₀ hb₁ hbne ⟨a,ha,a',ha',hrne⟩
      exact Or.inl (p.quantitative (by omega) hR hB)

end MatchingStability

#print axioms MatchingStability.two_colour_rectangle_of_component_witnesses
#print axioms MatchingStability.quantitative_bipartite_classification
