import UpperFromAbsorptions
import EC1AbsorptionOriginal
import EC2AbsorptionOriginal
import EC3AbsorptionOriginal
import RamseyFromUpper

/-!
Full Benevides–Skokan large-even-cycle Ramsey theorem.
The finite extremal absorption and quantitative connected-matching stability
arguments are supplied in the imported proved modules. Attribution is retained
in those modules and the final self-contained submission header.
-/

theorem OMA.solution :
    type_of% @Erdos556.erdos_556.variants.benevides_skokan_large_even := by
  apply MatchingStability.ramsey_from_upper
  exact MatchingStability.eventual_upper_of_absorptions
    MatchingStability.ec1_original MatchingStability.ec2_original MatchingStability.ec3_original

#print axioms OMA.solution
