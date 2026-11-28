import ConnectedMatchingCore
import ConnectedMatchingDeletion
import ConnectedMatchingBridges

/-!
Balanced cuts missing one color, and the four-block conclusion obtained from
the exact two-color bipartite classification. Credit: @fqlx.
-/

open SimpleGraph

namespace MatchingStability

def BalancedMissingCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ A D : Finset V, Disjoint A D ∧ A ∪ D = Finset.univ ∧
    A.card = 2 * m ∧ D.card = 2 * m + 1 ∧
    ∀ a ∈ A, ∀ d ∈ D, ¬ G.Adj a d

theorem component_large_of_no_balanced_cut
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (m : ℕ)
    (hsize : Fintype.card V = 4 * m + 1) (hnoCut : ¬ BalancedMissingCut G m)
    (C : G.ConnectedComponent) (hC : HasCM C.toSimpleGraph m) :
    2 * m + 2 ≤ C.supp.ncard := by
  classical
  by_contra! hsmall
  have hlower : 2 * m ≤ C.supp.ncard := by
    obtain ⟨M, _, hMsize, _⟩ := hC
    have hbound := Set.ncard_le_card M.verts
    change M.verts.ncard ≤ Nat.card C.supp at hbound
    simp only [Nat.card_coe_set_eq] at hbound
    omega
  let T := C.supp.toFinset
  have hTcard : T.card = C.supp.ncard := (Set.ncard_eq_toFinset_card' _).symm
  have hNotJoin : ∀ u ∈ T, ∀ v ∈ Finset.univ \ T, ¬ G.Adj u v := by
    intro u hu v hv huv
    have hvC := C.mem_supp_of_adj_mem_supp (by simpa [T] using hu) huv
    exact (Finset.mem_sdiff.mp hv).2 (by simpa [T] using hvC)
  have hCases : T.card = 2 * m ∨ T.card = 2 * m + 1 := by omega
  apply hnoCut
  rcases hCases with hT | hT
  · refine ⟨T, Finset.univ \ T, disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ _), hT, ?_, hNotJoin⟩
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hsize, hT]
    omega
  · refine ⟨Finset.univ \ T, T, disjoint_sdiff_self_left,
      Finset.sdiff_union_of_subset (Finset.subset_univ _), ?_, hT, ?_⟩
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hsize, hT]
      omega
    · intro u hu v hv huv
      exact hNotJoin v hv u hu huv.symm

theorem three_color_cover_permuted
    {V : Type*} (c : Fin 3 → SimpleGraph V) (σ : Equiv.Perm (Fin 3))
    (hcover : ∀ u v, u ≠ v → ∃ k, (c k).Adj u v) {u v : V} (hne : u ≠ v) :
    (c (σ 0)).Adj u v ∨ (c (σ 1)).Adj u v ∨ (c (σ 2)).Adj u v := by
  obtain ⟨k, hk⟩ := hcover u v hne
  obtain ⟨j, hj⟩ : ∃ j, (c (σ j)).Adj u v := ⟨σ.symm k, by simpa using hk⟩
  fin_cases j
  · exact Or.inl hj
  · exact Or.inr (Or.inl hj)
  · exact Or.inr (Or.inr hj)

theorem four_block_core_of_balanced_cut
    {V : Type*} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V) (m : ℕ)
    (hcover : ∀ u v, u ≠ v → ∃ k, (c k).Adj u v)
    (hno : ∀ k, ¬ HasCM (c k) (m + 1))
    (i : Fin 3) (hcut : BalancedMissingCut (c i) m) :
    Nonempty (FourBlockCore c m) := by
  classical
  obtain ⟨A, D, hAD, _, hAcard, hDcard, hMissing⟩ := hcut
  let σ := Equiv.swap i (2 : Fin 3)
  let R := c (σ 0)
  let B := c (σ 1)
  let H := c (σ 2)
  have hGreen : σ 2 = i := by simp [σ]
  have hCoverRB : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d ∨ B.Adj a d := by
    intro a ha d hd
    have hne : a ≠ d := fun h => Finset.disjoint_left.mp hAD ha (h.symm ▸ hd)
    rcases three_color_cover_permuted c σ hcover hne with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hMissing a ha d hd (by simpa only [hGreen] using h)).elim
  let R' := R.between (A : Set V) (D : Set V)
  let B' := B.between (A : Set V) (D : Set V)
  have hADset : Disjoint (A : Set V) (D : Set V) := by
    simpa using hAD
  have hRbip : R'.IsBipartiteWith (A : Set V) (D : Set V) := R.between_isBipartiteWith hADset
  have hBbip : B'.IsBipartiteWith (A : Set V) (D : Set V) := B.between_isBipartiteWith hADset
  have hR'no : ¬ HasCM R' (m + 1) := fun h => hno (σ 0) (h.mono R.between_le)
  have hB'no : ¬ HasCM B' (m + 1) := fun h => hno (σ 1) (h.mono B.between_le)
  have hCross : ∀ a ∈ A, ∀ d ∈ D, R'.Adj a d ∨ B'.Adj a d := by
    intro a ha d hd
    rcases hCoverRB a ha d hd with h | h
    · exact Or.inl ⟨h, Or.inl ⟨ha, hd⟩⟩
    · exact Or.inr ⟨h, Or.inl ⟨ha, hd⟩⟩
  obtain ⟨X, Y, Z, W, hXY, hXYunion, hZW, hZWunion, hXcard, hYcard, hZcard,
    hRXZ', hRYW', hBXW', hBYZ'⟩ := bipartite_two_color_exact R' B' A D m hAD hAcard hDcard
      hRbip hBbip hCross hR'no hB'no
  have hSides : Disjoint (X ∪ Y) (Z ∪ W) := by rw [hXYunion, hZWunion]; exact hAD
  have hXZ : Disjoint X Z := hSides.mono Finset.subset_union_left Finset.subset_union_left
  have hXW : Disjoint X W := hSides.mono Finset.subset_union_left Finset.subset_union_right
  have hYZ : Disjoint Y Z := hSides.mono Finset.subset_union_right Finset.subset_union_left
  have hYW : Disjoint Y W := hSides.mono Finset.subset_union_right Finset.subset_union_right
  have hRXZ : ∀ x ∈ X, ∀ z ∈ Z, R.Adj x z := fun x hx z hz => (hRXZ' x hx z hz).1.1
  have hRYW : ∀ y ∈ Y, ∀ w ∈ W, R.Adj y w := fun y hy w hw => (hRYW' y hy w hw).1.1
  have hBXW : ∀ x ∈ X, ∀ w ∈ W, B.Adj x w := fun x hx w hw => (hBXW' x hx w hw).1.1
  have hBYZ : ∀ y ∈ Y, ∀ z ∈ Z, B.Adj y z := fun y hy z hz => (hBYZ' y hy z hz).1.1
  have hZWcard : Z.card + W.card = 2 * m + 1 := by
    rw [← Finset.card_union_of_disjoint hZW, hZWunion, hDcard]
  have hWlarge : m + 1 ≤ W.card := by omega
  have hRedRegions : Disjoint ((X : Set V) ∪ (Z : Set V)) ((Y : Set V) ∪ (W : Set V)) := by
    rw [Set.disjoint_left]
    intro u hu hu'
    rcases hu with hu | hu <;> rcases hu' with hu' | hu'
    · exact Finset.disjoint_left.mp hXY hu hu'
    · exact Finset.disjoint_left.mp hXW hu hu'
    · exact Finset.disjoint_left.mp hYZ hu' hu
    · exact Finset.disjoint_left.mp hZW hu hu'
  have hBlueRegions : Disjoint ((X : Set V) ∪ (W : Set V)) ((Y : Set V) ∪ (Z : Set V)) := by
    rw [Set.disjoint_left]
    intro u hu hu'
    rcases hu with hu | hu <;> rcases hu' with hu' | hu'
    · exact Finset.disjoint_left.mp hXY hu hu'
    · exact Finset.disjoint_left.mp hXZ hu hu'
    · exact Finset.disjoint_left.mp hYW hu' hu
    · exact Finset.disjoint_left.mp hZW hu' hu
  have hNoRed : Z.Nonempty → ∀ u ∈ (X : Set V) ∪ (Z : Set V),
      ∀ v ∈ (Y : Set V) ∪ (W : Set V), ¬ R.Adj u v := by
    intro hZ u hu v hv huv
    have hz : 1 ≤ Z.card := Finset.card_pos.mpr hZ
    have hcm := HasCM.of_bridged_complete_joins R X Z Y W 1 m hXZ hYW hRedRegions
      (by omega) hz hYcard.ge (by omega) hRXZ hRYW u v hu hv huv
    exact hno (σ 0) (by simpa only [Nat.add_comm 1 m] using hcm)
  have hNoBlue : Z.Nonempty → ∀ u ∈ (X : Set V) ∪ (W : Set V),
      ∀ v ∈ (Y : Set V) ∪ (Z : Set V), ¬ B.Adj u v := by
    intro hZ u hu v hv huv
    have hz : 1 ≤ Z.card := Finset.card_pos.mpr hZ
    exact hno (σ 1) (HasCM.of_bridged_complete_joins B X W Y Z m 1 hXW hYZ hBlueRegions
      hXcard.ge (by omega) (by omega) hz hBXW hBYZ u v hu hv huv)
  have hHZW : ∀ z ∈ Z, ∀ w ∈ W, H.Adj z w := by
    intro z hz w hw
    have hne : z ≠ w := fun h => Finset.disjoint_left.mp hZW hz (h.symm ▸ hw)
    rcases three_color_cover_permuted c σ hcover hne with h | h | h
    · exact (hNoRed ⟨z, hz⟩ z (Or.inr hz) w (Or.inr hw) h).elim
    · exact (hNoBlue ⟨z, hz⟩ w (Or.inr hw) z (Or.inr hz) h.symm).elim
    · exact h
  have hHXY : Z.Nonempty → ∀ x ∈ X, ∀ y ∈ Y, H.Adj x y := by
    intro hZ x hx y hy
    have hne : x ≠ y := fun h => Finset.disjoint_left.mp hXY hx (h.symm ▸ hy)
    rcases three_color_cover_permuted c σ hcover hne with h | h | h
    · exact (hNoRed hZ x (Or.inl hx) y (Or.inl hy) h).elim
    · exact (hNoBlue hZ x (Or.inl hx) y (Or.inl hy) h).elim
    · exact h
  have hHW : m + 2 ≤ W.card → H.IsClique (W : Set V) := by
    intro hW u hu v hv huv
    have hWminus : m + 1 ≤ (W.erase u).card := by
      rw [Finset.card_erase_of_mem hu]
      omega
    have hvErase : v ∈ W.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    have hnotR : ¬ R.Adj u v := by
      intro h
      exact hno (σ 0) (HasCM.of_complete_join_and_extra_edge R Y (W.erase u) m
        (hYW.mono_right (Finset.erase_subset u W)) hYcard.ge hWminus
        (fun y hy w hw => hRYW y hy w (Finset.mem_of_mem_erase hw)) u v
        (fun huY => Finset.disjoint_left.mp hYW huY hu) (Finset.notMem_erase _ _)
        hvErase h)
    have hnotB : ¬ B.Adj u v := by
      intro h
      exact hno (σ 1) (HasCM.of_complete_join_and_extra_edge B X (W.erase u) m
        (hXW.mono_right (Finset.erase_subset u W)) hXcard.ge hWminus
        (fun x hx w hw => hBXW x hx w (Finset.mem_of_mem_erase hw)) u v
        (fun huX => Finset.disjoint_left.mp hXW huX hu) (Finset.notMem_erase _ _)
        hvErase h)
    rcases three_color_cover_permuted c σ hcover huv with h | h | h
    · exact (hnotR h).elim
    · exact (hnotB h).elim
    · exact h
  exact ⟨{
    colors := σ, X := X, Y := Y, Z := Z, W := W,
    disjointXY := hXY, disjointZW := hZW, disjointSides := hSides,
    cardX := hXcard, cardY := hYcard, cardZ := hZcard, cardZW := hZWcard,
    redXZ := hRXZ, redYW := hRYW, blueXW := hBXW, blueYZ := hBYZ,
    greenZW := hHZW, greenXY := hHXY, greenW := hHW }⟩

#print axioms component_large_of_no_balanced_cut
#print axioms four_block_core_of_balanced_cut

end MatchingStability
