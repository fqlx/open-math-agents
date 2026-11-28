import RefinedReductionAudit
import PermutedHostStability
import EC1AbsorptionOriginal
import EC2AbsorptionOriginal
import EC3AbsorptionOriginal

 theorem MatchingStability.refined_large_even_ramsey :
    type_of% @Erdos556.erdos_556.variants.benevides_skokan_large_even := by
  apply OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R3.main
  · exact MatchingStability.ec1_original
  · exact MatchingStability.ec2_original
  · exact MatchingStability.ec3_original
  · exact MatchingStability.permuted_host_stability

#print axioms MatchingStability.refined_large_even_ramsey
