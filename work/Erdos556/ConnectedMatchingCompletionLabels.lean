import ConnectedMatchingStarLabels
import ConnectedMatchingComponents
import Mathlib.Data.Fintype.EquivFin

/-!
The bounded-label multicolouring produced by saturation, ready for the
quantitative completion argument. New proof: @fqlx.
-/

open SimpleGraph

namespace MatchingStability

/-- Saturating a connected-matching-free multicolouring on at most `b*s`
vertices gives at most `b+1` component labels in each colour. Tail labels can
always be chosen in the common finite type `Option V`. -/
theorem exists_saturated_star_multicolouring
    {V : Type*} [Fintype V] (c : Fin 3 → SimpleGraph V) (s b : ℕ)
    (hs : 1 ≤ s) (hsize : Fintype.card V ≤ b*s)
    (hno : ∀ k, ¬ HasCM (c k) s) :
    ∃ C : Fin 3 → SimpleGraph V,
      c ≤ C ∧ (∀ k, ¬ HasCM (C k) s) ∧
      ∃ comp : Fin 3 → V → Fin (b+1),
      ∃ head : Fin 3 → V → Prop,
      ∃ leaf : Fin 3 → V → Option V,
        ∀ k u v, (C k).Adj u v ↔ u ≠ v ∧ comp k u = comp k v ∧
          (head k u ∨ head k v ∨ leaf k u = leaf k v) := by
  classical
  obtain ⟨C,hcC,hC,hmax⟩ := exists_maximal_multicolouring c s hno
  have hmaxC (k : Fin 3) :
      ∀ H : SimpleGraph V, C k ≤ H → ¬ HasCM H s → H = C k :=
    maximal_colour_of_multicolouring C s hC hmax k
  have hemb (k : Fin 3) : Nonempty ((C k).ConnectedComponent ↪ Fin (b+1)) := by
    letI := Fintype.ofFinite (C k).ConnectedComponent
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using
      component_count_le (C k) s b hs hsize (hC k) (hmaxC k)
  let emb (k : Fin 3) : (C k).ConnectedComponent ↪ Fin (b+1) :=
    Classical.choice (hemb k)
  choose head leaf hform using
    fun k => maximal_no_connected_matching_representation (C k) s (hC k) (hmaxC k)
  refine ⟨C,hcC,hC,(fun k v => emb k ((C k).connectedComponentMk v)),head,leaf,?_⟩
  intro k u v
  simpa only [(emb k).injective.eq_iff] using hform k u v

/-- The `b=4` interface used for three-colour even-cycle stability. -/
theorem exists_five_component_multicolouring
    {V : Type*} [Fintype V] (c : Fin 3 → SimpleGraph V) (s : ℕ)
    (hs : 1 ≤ s) (hsize : Fintype.card V ≤ 4*s)
    (hno : ∀ k, ¬ HasCM (c k) s) :
    ∃ C : Fin 3 → SimpleGraph V,
      c ≤ C ∧ (∀ k, ¬ HasCM (C k) s) ∧
      ∃ comp : Fin 3 → V → Fin 5,
      ∃ head : Fin 3 → V → Prop,
      ∃ leaf : Fin 3 → V → Option V,
        ∀ k u v, (C k).Adj u v ↔ u ≠ v ∧ comp k u = comp k v ∧
          (head k u ∨ head k v ∨ leaf k u = leaf k v) :=
  exists_saturated_star_multicolouring c s 4 hs hsize hno

end MatchingStability

#print axioms MatchingStability.exists_saturated_star_multicolouring
#print axioms MatchingStability.exists_five_component_multicolouring
