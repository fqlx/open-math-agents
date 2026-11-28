import ConnectedMatchingBalancedCut
import FourBlockAugmentation

/-!
The complete finite induction behind Letzter's Lemma 5.1, including its
connected-matching Ramsey consequence. The argument works for multicolored
complete graphs. Credit: @fqlx.
-/

open SimpleGraph

namespace MatchingStability

universe u

theorem finite_connected_matching_classification (m : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V),
      Fintype.card V = 4 * m + 1 →
      (∀ a b, a ≠ b → ∃ k, (c k).Adj a b) →
      (∀ k, ¬ HasCM (c k) (m + 1)) → Nonempty (FourBlockCore c m) := by
  induction m with
  | zero =>
    intro V _ _ c hsize _ _
    have hpos : 0 < Fintype.card V := by omega
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨FourBlockCore.zero c v⟩
  | succ n ih =>
    intro V _ _ c hsize hcover hno
    classical
    by_cases hcut : ∃ i, BalancedMissingCut (c i) (n + 1)
    · obtain ⟨i, hi⟩ := hcut
      exact four_block_core_of_balanced_cut c (n + 1) hcover hno i hi
    · have hNoCut : ∀ i, ¬ BalancedMissingCut (c i) (n + 1) := fun i hi => hcut ⟨i, hi⟩
      have hlarge : ∀ i, ∀ C : (c i).ConnectedComponent, HasCM C.toSimpleGraph (n + 1) →
          2 * (n + 1) + 2 ≤ C.supp.ncard := by
        intro i C hC
        exact component_large_of_no_balanced_cut (c i) (n + 1) hsize (hNoCut i) C hC
      have hpos : 0 < Fintype.card V := by omega
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
      have hdelete : ∀ i, ∃ v : V, ¬ HasCM ((c i).induce ({v}ᶜ : Set V)) (n + 1) := by
        intro i
        exact exists_vertex_killing_CM (c i) v₀ (n + 1) (by omega) (by omega) (hno i) (hlarge i)
      choose v hv using hdelete
      let D : Finset V := Finset.univ.image v
      have hDcard : D.card ≤ 3 := by
        exact (Finset.card_image_le).trans (by simp)
      let S : Set V := (D : Set V)ᶜ
      have hScard : 4 * n + 2 ≤ Fintype.card S := by
        have hsum := Set.ncard_add_ncard_compl (D : Set V)
        have hs : S.ncard = Fintype.card S := by
          rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        simp only [Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hsum
        change D.card + S.ncard = Fintype.card V at hsum
        omega
      let G : Fin 3 → SimpleGraph S := fun i => (c i).induce S
      have hGcover : ∀ a b : S, a ≠ b → ∃ k, (G k).Adj a b := by
        intro a b hab
        exact hcover a b (Subtype.val_injective.ne hab)
      have hGno : ∀ i, ¬ HasCM (G i) (n + 1) := by
        intro i h
        have hS : S ⊆ ({v i}ᶜ : Set V) := by
          intro x hx hxi
          have hmem : v i ∈ D := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          exact hx (hxi.symm ▸ hmem)
        exact hv i (h.map ((c i).induceHomOfLE hS).toHom ((c i).induceHomOfLE hS).injective)
      obtain ⟨T, _, hTcard⟩ := Finset.exists_subset_card_eq
        (show 4 * n + 1 ≤ (Finset.univ : Finset S).card by simpa using (by omega : 4 * n + 1 ≤ Fintype.card S))
      let H : Fin 3 → SimpleGraph T := fun i => (G i).induce (T : Set S)
      have hHsize : Fintype.card T = 4 * n + 1 := by simpa using hTcard
      have hHcover : ∀ a b : T, a ≠ b → ∃ k, (H k).Adj a b := by
        intro a b hab
        exact hGcover a b (Subtype.val_injective.ne hab)
      have hHno : ∀ k, ¬ HasCM (H k) (n + 1) := fun k h =>
        hGno k (h.map (Embedding.induce _).toHom Subtype.val_injective)
      obtain ⟨p⟩ := ih H hHsize hHcover hHno
      let pS : FourBlockCore G n := p.map (Function.Embedding.subtype _) (fun _ _ _ h => h)
      obtain ⟨x, hx⟩ := pS.exists_outside (by omega)
      obtain ⟨k, hk⟩ := FourBlockCore.augment G n pS hGcover x hx
      exact (hGno k hk).elim

theorem complete_three_color_hasCM
    {V : Type u} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V) (m : ℕ)
    (hsize : Fintype.card V = 4 * m + 1)
    (hcover : ∀ u v, u ≠ v → ∃ k, (c k).Adj u v) :
    ∃ k, HasCM (c k) m := by
  classical
  by_contra! hno
  have hnoLarger : ∀ k, ¬ HasCM (c k) (m + 1) := by
    rintro k ⟨M, hM, hcard, hcon⟩
    exact hno k ⟨M, hM, by omega, hcon⟩
  obtain ⟨p⟩ := finite_connected_matching_classification m c hsize hcover hnoLarger
  have hYW : Disjoint p.Y p.W :=
    p.disjointSides.mono Finset.subset_union_right Finset.subset_union_right
  have hW : m ≤ p.W.card := by have hz := p.cardZ; have hzw := p.cardZW; omega
  exact hno (p.colors 0) (HasCM.of_complete_join (c (p.colors 0)) p.Y p.W m
    hYW p.cardY.ge hW p.redYW)

theorem complete_three_color_hasCM_of_card_le
    {V : Type u} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V) (m : ℕ)
    (hsize : 4 * m + 1 ≤ Fintype.card V)
    (hcover : ∀ u v, u ≠ v → ∃ k, (c k).Adj u v) :
    ∃ k, HasCM (c k) m := by
  classical
  obtain ⟨T, _, hTcard⟩ := Finset.exists_subset_card_eq
    (show 4 * m + 1 ≤ (Finset.univ : Finset V).card by simpa using hsize)
  let d : Fin 3 → SimpleGraph T := fun i => (c i).induce (T : Set V)
  have hTsize : Fintype.card T = 4 * m + 1 := by simpa using hTcard
  have hTcover : ∀ a b : T, a ≠ b → ∃ k, (d k).Adj a b := by
    intro a b hab
    exact hcover a b (Subtype.val_injective.ne hab)
  obtain ⟨k, hk⟩ := complete_three_color_hasCM d m hTsize hTcover
  exact ⟨k, hk.map (Embedding.induce _).toHom Subtype.val_injective⟩

#print axioms finite_connected_matching_classification
#print axioms complete_three_color_hasCM
#print axioms complete_three_color_hasCM_of_card_le

end MatchingStability
