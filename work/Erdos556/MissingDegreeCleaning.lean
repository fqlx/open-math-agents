import ConnectedMatchingCompletion
import Mathlib.Data.Fintype.EquivFin

/-!
From a bound on the total number of ordered missing pairs to a complete
reduced core, preserving every original color and every connected-matching
exclusion. Credit: @fqlx.
-/

open Finset SimpleGraph

namespace MatchingStability

theorem exists_low_missing_degree_subset
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (d : ℕ)
    (hsum : ∑ u : V,
      (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card ≤ d * d) :
    ∃ S : Finset V, Fintype.card V ≤ S.card + d ∧
      ∀ u ∈ S,
        (S.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card ≤ d := by
  classical
  let deg (u : V) :=
    (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card
  let bad := univ.filter (fun u => d < deg u)
  have hlow : bad.card * (d + 1) ≤ ∑ u : V, deg u := by
    calc
      _ = ∑ _u ∈ bad, (d + 1) := by simp
      _ ≤ ∑ u ∈ bad, deg u := by
        exact sum_le_sum fun u hu => (mem_filter.mp hu).2
      _ ≤ ∑ u : V, deg u := sum_le_sum_of_subset (filter_subset _ _)
  have hbad : bad.card ≤ d := by
    by_contra! h
    have hle : (d + 1) * (d + 1) ≤ d * d :=
      (Nat.mul_le_mul_right (d + 1) h).trans (hlow.trans hsum)
    nlinarith only [hle]
  let S := univ \ bad
  refine ⟨S,?_,?_⟩
  · have h := card_sdiff_add_card_eq_card (subset_univ bad)
    simp only [card_univ] at h
    change Fintype.card V ≤ (univ \ bad).card + d
    omega
  · intro u hu
    have hgood : deg u ≤ d := by
      have hn := (mem_sdiff.mp hu).2
      by_contra! h
      exact hn (mem_filter.mpr ⟨mem_univ _,h⟩)
    apply le_trans ?_ hgood
    exact card_le_card (filter_subset_filter _ (subset_univ _))

/-- A nearly complete multicoloring has a complete multicolored core. The
embedding records the original vertices and the extension keeps all original
edges. Its loss is linear in the square-root missing-pair bound. -/
theorem exists_complete_core
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (s d : ℕ) (hs : 1 ≤ s) (hsize : Fintype.card V ≤ 4 * s)
    (hno : ∀ k, ¬ HasCM (c k) s)
    (hsum : ∑ u : V,
      (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card ≤ d * d) :
    ∃ (q : ℕ) (f : Fin q ↪ V) (C : Fin 3 → SimpleGraph (Fin q)),
      Fintype.card V ≤ q + 2000001 * d ∧ q ≤ Fintype.card V ∧
      (∀ k u v, (c k).Adj (f u) (f v) → (C k).Adj u v) ∧
      (∀ k, ¬ HasCM (C k) s) ∧
      ∀ u v, u ≠ v → ∃ k, (C k).Adj u v := by
  classical
  obtain ⟨S,hScard,hSdegree⟩ := exists_low_missing_degree_subset c d hsum
  let cS : Fin 3 → SimpleGraph S := fun k => (c k).induce (S : Set V)
  have hSsize : Fintype.card S ≤ 4 * s := by
    have h := card_le_univ S
    simpa only [Fintype.card_coe] using h.trans hsize
  have hSno (k : Fin 3) : ¬ HasCM (cS k) s := by
    intro h
    exact hno k (h.map ⟨Subtype.val,fun he => he⟩ Subtype.val_injective)
  have hSdeg (u : S) :
      (univ.filter (fun v : S => u ≠ v ∧ ∀ k, ¬ (cS k).Adj u v)).card ≤ d := by
    apply le_trans ?_ (hSdegree u u.property)
    apply card_le_card_of_injOn (fun v : S => (v : V))
    · intro v hv
      obtain ⟨_,hne,hv⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨v.property,fun h => hne (Subtype.ext h),hv⟩
    · intro u _ v _ h
      exact Subtype.ext h
  obtain ⟨D,Z,hcD,hD,hZ,hcomplete⟩ := complete_extension_after_deletion
    cS s d hs hSsize hSno hSdeg
  let T : Finset S := univ \ Z
  let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (by simp)).symm
  let f : Fin T.card ↪ V :=
    ⟨fun u => ((e u : T) : S).val,
      fun u v h => e.injective (Subtype.ext (Subtype.ext h))⟩
  let C : Fin 3 → SimpleGraph (Fin T.card) :=
    fun k => (D k).comap (fun u => (e u : S))
  have hTcard : T.card + Z.card = S.card := by
    simpa only [card_univ,Fintype.card_coe] using
      card_sdiff_add_card_eq_card (subset_univ Z)
  have hmapinj : Function.Injective (fun u : Fin T.card => (e u : S)) :=
    fun u v h => e.injective (Subtype.ext h)
  refine ⟨T.card,f,C,by omega,?_,?_,?_,?_⟩
  · simpa using Fintype.card_le_of_injective f f.injective
  · intro k u v huv
    exact hcD k huv
  · intro k h
    exact hD k (h.map ⟨fun u => (e u : S),fun he => he⟩ hmapinj)
  · intro u v huv
    apply hcomplete (e u : S) (e v : S)
    · exact (mem_sdiff.mp (e u).property).2
    · exact (mem_sdiff.mp (e v).property).2
    · exact fun h => huv (hmapinj h)

end MatchingStability

#print axioms MatchingStability.exists_low_missing_degree_subset
#print axioms MatchingStability.exists_complete_core
