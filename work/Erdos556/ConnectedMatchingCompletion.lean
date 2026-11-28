import ConnectedMatchingCompletionLabels
import LetzterCompletion

open Finset SimpleGraph

namespace MatchingStability

/-- Quantitative completion for three-colour connected matchings. Saturate
each colour without creating the forbidden matching, then delete the endpoints
of a maximal family of remaining nonedges. -/
theorem complete_extension_after_deletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (s d : ℕ) (hs : 1 ≤ s) (hsize : Fintype.card V ≤ 4*s)
    (hno : ∀ k, ¬ HasCM (c k) s)
    (hdegree : ∀ u : V,
      (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card ≤ d) :
    ∃ (C : Fin 3 → SimpleGraph V) (Z : Finset V),
      c ≤ C ∧ (∀ k, ¬ HasCM (C k) s) ∧ Z.card ≤ 2000000*d ∧
      ∀ u v : V, u ∉ Z → v ∉ Z → u ≠ v → ∃ k, (C k).Adj u v := by
  classical
  obtain ⟨C,hcC,hC,comp,head,leaf,hform⟩ :=
    exists_five_component_multicolouring c s hs hsize hno
  have hdegreeC (u : V) :
      (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (C k).Adj u v)).card ≤ d := by
    apply le_trans ?_ (hdegree u)
    apply card_le_card
    intro v hv
    obtain ⟨_,hne,hn⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_univ _,hne,fun k hk => hn k (hcC k hk)⟩
  obtain ⟨Z,hZ,hcomplete⟩ := LetzterCuts.delete_vertices_to_complete
    C comp head leaf hform d hdegreeC
  have hZ' : Z.card ≤ 2000000*d := by
    simpa using hZ
  exact ⟨C,Z,hcC,hC,hZ',hcomplete⟩

end MatchingStability

#print axioms MatchingStability.complete_extension_after_deletion
