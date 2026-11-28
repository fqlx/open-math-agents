import OMAReductions.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1
import EC1Absorption
import EC1OriginalInterface

/-!
Named form of the locally reference-accepted R1.H1 proof, for composition.
The absorption development and exact cardinality interface are unchanged.
Credit: @fqlx; the imported modules retain the underlying source notices.
-/

theorem MatchingStability.ec1_original :
    OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1.H1 := by
  apply EC1OriginalInterface.original_of_finite
  intro V _ _ c _ W m hm hV hdis hsum α hα hlower hdense hcover hunique
  exact EC1Absorption.finite_absorption c W m hm hV hdis hsum α hα hlower hdense hcover hunique

#print axioms MatchingStability.ec1_original
