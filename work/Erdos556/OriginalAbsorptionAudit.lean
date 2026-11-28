import EC1AbsorptionOriginal
import EC2AbsorptionOriginal
import EC3AbsorptionOriginal
import RamseyFromUpper
import OriginalAbsorptionStatements
import UpperFromAbsorptions

/- All named original interfaces coexist in one environment. -/

example : EC1OriginalInterface.OriginalEC1 := MatchingStability.ec1_original
example : MatchingStability.OriginalEC2 := MatchingStability.ec2_original
example : MatchingStability.OriginalEC3 := MatchingStability.ec3_original

theorem MatchingStability.original_large_even_ramsey :
    type_of% @Erdos556.erdos_556.variants.benevides_skokan_large_even :=
  MatchingStability.ramsey_from_upper
    (MatchingStability.eventual_upper_of_absorptions
      MatchingStability.ec1_original MatchingStability.ec2_original
      MatchingStability.ec3_original)

#print axioms MatchingStability.ec1_original
#print axioms MatchingStability.ec2_original
#print axioms MatchingStability.ec3_original
#print axioms MatchingStability.ramsey_from_upper
#print axioms MatchingStability.original_large_even_ramsey
