import LargeMissingCut

/-!
Independent essential-vertex deletions in the three colors produce a large
two-color cut. The exact loss is three times the matching-threshold gap.
Credit: @fqlx.
-/

open SimpleGraph

namespace MatchingStability

universe u

theorem delete_to_lower_CM_threshold (r : ℕ) (hr : 1 ≤ r) (s : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      r ≤ s → 2 * r + 2 * s ≤ Fintype.card V + 1 →
      ¬ HasCM G s → ¬ LargeMissingCut G r →
      ∃ D : Finset V, D.card ≤ s - r ∧
        ¬ HasCM (G.induce ((D : Set V)ᶜ)) r := by
  induction s with
  | zero =>
    intro V _ _ G hrs
    omega
  | succ t ih =>
    intro V _ _ G hrs hsize hno hnoCut
    classical
    by_cases hrt : r ≤ t
    · have hpos : 0 < Fintype.card V := by omega
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
      have hlarge : ∀ C : G.ConnectedComponent, HasCM C.toSimpleGraph t →
          2 * t + 2 ≤ C.supp.ncard :=
        component_large_of_no_large_missing_cut G r t hrt hsize hnoCut
      have hunique : ∀ C D : G.ConnectedComponent, HasCM C.toSimpleGraph t →
          HasCM D.toSimpleGraph t → C = D :=
        component_unique_of_no_large_missing_cut G r t hrt hnoCut
      obtain ⟨v, hv⟩ := exists_vertex_killing_CM_of_unique_component G v₀ t
        (by omega) hno hlarge hunique
      let S : Set V := ({v} : Set V)ᶜ
      let H := G.induce S
      have hScard : Fintype.card S + 1 = Fintype.card V := by
        have hsum := Set.ncard_add_ncard_compl ({v} : Set V)
        have hs : S.ncard = Fintype.card S := by
          rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        simp only [Set.ncard_singleton, Nat.card_eq_fintype_card] at hsum
        change 1 + S.ncard = Fintype.card V at hsum
        omega
      have hHsize : 2 * r + 2 * t ≤ Fintype.card S + 1 := by omega
      have hHnoCut : ¬ LargeMissingCut H r := fun h =>
        hnoCut (h.map (Embedding.induce S))
      obtain ⟨D', hD'card, hD'no⟩ := ih H hrt hHsize hv hHnoCut
      let D : Finset V := insert v (D'.map (Function.Embedding.subtype S))
      have hvNot : v ∉ D'.map (Function.Embedding.subtype S) := by
        rintro h
        obtain ⟨x, _, hx⟩ := Finset.mem_map.mp h
        exact x.property hx
      have hDcard : D.card ≤ t + 1 - r := by
        have hc : D.card = D'.card + 1 := by
          simp only [D, Finset.card_insert_of_notMem hvNot, Finset.card_map]
        omega
      refine ⟨D, hDcard, ?_⟩
      intro hCM
      have hNotV : ∀ x : ↥((D : Set V)ᶜ), (x : V) ≠ v := by
        intro x hx
        exact x.property (by simp [D, hx])
      let g : ↥((D : Set V)ᶜ) → S := fun x => ⟨x, hNotV x⟩
      have hg : ∀ x : ↥((D : Set V)ᶜ), g x ∉ D' := by
        intro x hx
        apply x.property
        apply Finset.mem_insert_of_mem
        exact Finset.mem_map.mpr ⟨g x, hx, rfl⟩
      let f : (G.induce ((D : Set V)ᶜ)) →g (H.induce ((D' : Set S)ᶜ)) := {
        toFun := fun x => ⟨g x, hg x⟩
        map_rel' := fun h => h }
      have hf : Function.Injective f := by
        intro x y hxy
        apply Subtype.ext
        exact congrArg (fun z : ↥((D' : Set S)ᶜ) => z.val.val) hxy
      exact hD'no (hCM.map f hf)
    · have heq : r = t + 1 := by omega
      refine ⟨∅, by simp, ?_⟩
      intro h
      exact hno (heq ▸ h.map (Embedding.induce _).toHom Subtype.val_injective)

theorem large_missing_cut_of_complete_three_color
    {V : Type u} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V)
    (r s : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s)
    (hsize : 3 * s + r + 1 ≤ Fintype.card V)
    (hcover : ∀ u v, u ≠ v → ∃ k, (c k).Adj u v)
    (hno : ∀ k, ¬ HasCM (c k) s) :
    ∃ k, LargeMissingCut (c k) r := by
  classical
  by_contra! hnoCut
  have hsize' : 2 * r + 2 * s ≤ Fintype.card V + 1 := by omega
  have hdel : ∀ k, ∃ D : Finset V, D.card ≤ s - r ∧
      ¬ HasCM ((c k).induce ((D : Set V)ᶜ)) r := by
    intro k
    exact delete_to_lower_CM_threshold r hr s (c k) hrs hsize' (hno k) (hnoCut k)
  choose D hDcard hDno using hdel
  let E := (D 0 ∪ D 1) ∪ D 2
  have hEcard : E.card ≤ 3 * (s - r) := by
    have h01 := Finset.card_union_le (D 0) (D 1)
    have h012 := Finset.card_union_le (D 0 ∪ D 1) (D 2)
    have h0 := hDcard 0
    have h1 := hDcard 1
    have h2 := hDcard 2
    change (D 0 ∪ D 1 ∪ D 2).card ≤ 3 * (s - r)
    omega
  have hDE : ∀ k, D k ⊆ E := by
    intro k
    fin_cases k
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · exact Finset.subset_union_right.trans Finset.subset_union_left
    · exact Finset.subset_union_right
  let T : Set V := (E : Set V)ᶜ
  let d : Fin 3 → SimpleGraph T := fun k => (c k).induce T
  have hTcard : 4 * r + 1 ≤ Fintype.card T := by
    have hsum := Set.ncard_add_ncard_compl (E : Set V)
    have ht : T.ncard = Fintype.card T := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    simp only [Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hsum
    change E.card + T.ncard = Fintype.card V at hsum
    omega
  have hdcover : ∀ u v : T, u ≠ v → ∃ k, (d k).Adj u v := by
    intro u v huv
    exact hcover u v (Subtype.val_injective.ne huv)
  obtain ⟨k, hk⟩ := complete_three_color_hasCM_of_card_le d r hTcard hdcover
  have hTD : T ⊆ ((D k : Set V)ᶜ) := by
    intro x hx hxD
    exact hx (hDE k hxD)
  exact hDno k (hk.map ((c k).induceHomOfLE hTD).toHom
    ((c k).induceHomOfLE hTD).injective)

theorem quantitative_large_missing_cut
    {V : Type u} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V)
    (m h : ℕ) (hh : 1 ≤ h) (hm : 1000 * h ≤ m)
    (hsize : Fintype.card V = 4 * m)
    (hcover : ∀ u v, u ≠ v → ∃ k, (c k).Adj u v)
    (hno : ∀ k, ¬ HasCM (c k) (m + h)) :
    ∃ k, LargeMissingCut (c k) (m - 4 * h) := by
  apply large_missing_cut_of_complete_three_color c (m - 4 * h) (m + h)
    (by omega) (by omega) (by omega) hcover hno

#print axioms delete_to_lower_CM_threshold
#print axioms large_missing_cut_of_complete_three_color
#print axioms quantitative_large_missing_cut

end MatchingStability
