import Polygon
import Disk
import Remaining

open OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4 in
theorem sphereClassificationSuffices (classify : H1) :
    type_of% @PoincareConjecture.poincare_conjecture.variants.dimension_two :=
  sphereRecognitionSuffices (main classify OMA.solution OMA.polygonDiskExclusion)

#print axioms sphereClassificationSuffices
