import ErdosGallaiAudit

/-!
Credit: @fqlx.
An unconditional Hamiltonicity lemma for the repaired PR14987.H3 configuration.
The missing smallness invariant `12 * Q.card ≤ A.card` is essential: the H3
statement in that PR without it has an explicit counterexample.

The imported closure proof was extracted and kernel-audited from the accepted
Łuczak proof by @hananzlt; its original Bondy--Chvátal development credits
Shuhao Song. This file is a scratch lemma, not a proof of the Ramsey target.
-/

open Finset SimpleGraph
namespace EC3RepairedHamiltonian

theorem hamiltonian_repaired_core {V : Type*} [Fintype V] [DecidableEq V]
    (m d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A Q D₀ D : Finset V)
    (hm : 2 ≤ m) (hd : 1 ≤ d) (hmd : 100 * d ≤ m)
    (hcard : Fintype.card V = 2 * m)
    (hcover : ∀ x, x ∈ A ∨ x ∈ Q ∨ x ∈ D)
    (hsum : A.card + Q.card + D.card = 2 * m)
    (hAQ : Disjoint A Q) (hAD : Disjoint A D) (hQD : Disjoint Q D)
    (hD₀D : D₀ ⊆ D) (hDsize : D.card ≤ D₀.card + 10 * d)
    (hclique : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y)
    (hAsize : 9 * m ≤ 10 * A.card)
    (hQsize : 12 * Q.card ≤ A.card)
    (hTsize : m + 10 * d ≤ A.card + Q.card)
    (hQdeg : ∀ q ∈ Q, A.card ≤ 3 * (A.filter (G.Adj q)).card ∧
      (D₀.filter (fun y => ¬ G.Adj q y)).card ≤ d)
    (hD₀deg : ∀ x ∈ D₀, (Q.filter (fun y => ¬ G.Adj x y)).card ≤ d ∧
      (A.filter (fun y => ¬ G.Adj x y)).card ≤ d)
    (hDdeg : ∀ x ∈ D, A.card ≤ 4 * (A.filter (G.Adj x)).card) :
    G.IsHamiltonian := by
  classical
  let H := G.qE
  have hGH : G ≤ H := SimpleGraph.rs G
  have closed (x y : V) (hne : x ≠ y)
      (hdeg : 2 * m ≤ H.degree x + H.degree y) : H.Adj x y :=
    SimpleGraph.rK G hne (by simpa only [hcard] using hdeg)
  have card_deg (X : Finset V) (x : V)
      (hx : ∀ y ∈ X, H.Adj x y) : X.card ≤ H.degree x := by
    exact card_le_card (show X ⊆ H.neighborFinset x from fun y hy => by
      simpa only [mem_neighborFinset] using hx y hy)
  have clique_deg (X : Finset V)
      (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → H.Adj x y)
      (x : V) (hx : x ∈ X) : X.card ≤ H.degree x + 1 := by
    have h := card_deg (X.erase x) x (by
      intro y hy
      rcases mem_erase.mp hy with ⟨hyx, hyX⟩
      exact hX x hx y hyX hyx.symm)
    have hc := card_erase_of_mem hx
    omega
  have part (X : Finset V) (x : V) :
      (X.filter (G.Adj x)).card + (X.filter (fun y => ¬ G.Adj x y)).card = X.card :=
    card_filter_add_card_filter_not (G.Adj x)
  have hA90 : 90 * d ≤ A.card := by omega
  have hAD₀ : Disjoint A D₀ := hAD.mono_right hD₀D
  have hQD₀ : Disjoint Q D₀ := hQD.mono_right hD₀D
  have hAcli : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → H.Adj x y :=
    fun x hx y hy hne => hGH (hclique x hx y hy hne)
  have hAdeg (x : V) (hx : x ∈ A) : A.card ≤ H.degree x + 1 :=
    clique_deg A hAcli x hx
  have initial_union_degree (X Y : Finset V) (hXY : Disjoint X Y) (x : V) :
      (X.filter (G.Adj x)).card + (Y.filter (G.Adj x)).card ≤ H.degree x := by
    have h := card_deg ((X.filter (G.Adj x)) ∪ (Y.filter (G.Adj x))) x (by
      intro y hy
      rcases mem_union.mp hy with hy | hy <;> exact hGH (mem_filter.mp hy).2)
    rw [card_union_of_disjoint (hXY.mono (filter_subset ..) (filter_subset ..))] at h
    exact h
  have hAQedges : ∀ x ∈ A, ∀ q ∈ Q, H.Adj x q := by
    intro x hx q hq
    apply closed x q (fun h => Finset.disjoint_left.mp hAQ hx (h.symm ▸ hq))
    have ha := hAdeg x hx
    have hq1 := (hQdeg q hq).1
    have hq2 := (hQdeg q hq).2
    have hp := part D₀ q
    have hu := initial_union_degree A D₀ hAD₀ q
    omega
  have hQafter (q : V) (hq : q ∈ Q) : A.card + D₀.card ≤ H.degree q + d := by
    have h := card_deg (A ∪ (D₀.filter (G.Adj q))) q (by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · exact (hAQedges x hx q hq).symm
      · exact hGH (mem_filter.mp hx).2)
    rw [card_union_of_disjoint (hAD₀.mono_right (filter_subset ..))] at h
    have hp := part D₀ q
    have hh := (hQdeg q hq).2
    omega
  have hQcli : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → H.Adj x y := by
    intro x hx y hy hne
    apply closed x y hne
    have hxdeg := hQafter x hx
    have hydeg := hQafter y hy
    omega
  let T := A ∪ Q
  have hTcard : T.card = A.card + Q.card := card_union_of_disjoint hAQ
  have hTcli : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → H.Adj x y := by
    intro x hx y hy hne
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hAcli x hx y hy hne
    · exact hAQedges x hx y hy
    · exact (hAQedges y hy x hx).symm
    · exact hQcli x hx y hy hne
  have hTD₀ : Disjoint T D₀ := disjoint_union_left.mpr ⟨hAD₀, hQD₀⟩
  have hD₀initial (x : V) (hx : x ∈ D₀) : T.card ≤ H.degree x + 2 * d := by
    have hu := initial_union_degree A Q hAQ x
    have ha := (hD₀deg x hx).2
    have hq := (hD₀deg x hx).1
    have hpa := part A x
    have hpq := part Q x
    omega
  have hTD₀edges : ∀ x ∈ T, ∀ y ∈ D₀, H.Adj x y := by
    intro x hx y hy
    apply closed x y (fun h => Finset.disjoint_left.mp hTD₀ hx (h.symm ▸ hy))
    have hxd := clique_deg T hTcli x hx
    have hyd := hD₀initial y hy
    omega
  have hD₀after (x : V) (hx : x ∈ D₀) : T.card ≤ H.degree x :=
    card_deg T x (fun y hy => (hTD₀edges y hy x hx).symm)
  have hD₀cli : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y → H.Adj x y := by
    intro x hx y hy hne
    apply closed x y hne
    have hxd := hD₀after x hx
    have hyd := hD₀after y hy
    omega
  let C := T ∪ D₀
  let P := D \ D₀
  have hCcard : C.card = A.card + Q.card + D₀.card := by
    change (T ∪ D₀).card = A.card + Q.card + D₀.card
    rw [card_union_of_disjoint hTD₀, hTcard]
  have hPcard : P.card + D₀.card = D.card := card_sdiff_add_card_eq_card hD₀D
  have hPsmall : P.card ≤ 10 * d := by omega
  have hCPsum : C.card + P.card = 2 * m := by omega
  have hCcli : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → H.Adj x y := by
    intro x hx y hy hne
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hTcli x hx y hy hne
    · exact hTD₀edges x hx y hy
    · exact (hTD₀edges y hy x hx).symm
    · exact hD₀cli x hx y hy hne
  have hCPdis : Disjoint C P := by
    apply Finset.disjoint_left.mpr
    intro x hxC hxP
    rcases mem_sdiff.mp hxP with ⟨hxD, hxnot⟩
    rcases mem_union.mp hxC with hxT | hxD₀
    · rcases mem_union.mp hxT with hxA | hxQ
      · exact Finset.disjoint_left.mp hAD hxA hxD
      · exact Finset.disjoint_left.mp hQD hxQ hxD
    · exact hxnot hxD₀
  have hPCedges : ∀ x ∈ P, ∀ y ∈ C, H.Adj x y := by
    intro x hx y hy
    apply closed x y (fun h => Finset.disjoint_left.mp hCPdis hy (h ▸ hx))
    have hyd := clique_deg C hCcli y hy
    have hxd := hDdeg x (mem_sdiff.mp hx).1
    have hsub := card_deg (A.filter (G.Adj x)) x (by
      intro z hz
      exact hGH (mem_filter.mp hz).2)
    omega
  have hPcli : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → H.Adj x y := by
    intro x hx y hy hne
    apply closed x y hne
    have hxd := card_deg C x (fun z hz => hPCedges x hx z hz)
    have hyd := card_deg C y (fun z hz => hPCedges y hy z hz)
    omega
  have hCPcover (x : V) : x ∈ C ∨ x ∈ P := by
    rcases hcover x with hxA | hxQ | hxD
    · exact Or.inl (mem_union_left _ (mem_union_left _ hxA))
    · exact Or.inl (mem_union_left _ (mem_union_right _ hxQ))
    · by_cases hxD₀ : x ∈ D₀
      · exact Or.inl (mem_union_right _ hxD₀)
      · exact Or.inr (mem_sdiff.mpr ⟨hxD, hxD₀⟩)
  have hall : ∀ x y : V, x ≠ y → H.Adj x y := by
    intro x y hne
    rcases hCPcover x with hx | hx <;> rcases hCPcover y with hy | hy
    · exact hCcli x hx y hy hne
    · exact (hPCedges y hy x hx).symm
    · exact hPCedges x hx y hy
    · exact hPcli x hx y hy hne
  apply SimpleGraph.sI.mp
  apply SimpleGraph.x3 (G := H) (by omega)
  intro x
  have h := clique_deg univ (fun u _ v _ hne => hall u v hne) x (mem_univ x)
  rw [card_univ] at h
  omega

end EC3RepairedHamiltonian

#print axioms EC3RepairedHamiltonian.hamiltonian_repaired_core
