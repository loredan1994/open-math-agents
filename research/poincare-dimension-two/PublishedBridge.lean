import ClassificationAdapter
import SingleInput

/-! The external surface classification implies this exact version of the dimension-two Poincaré theorem. -/
theorem publishedClassificationImpliesPoincare (h : PublishedSurfaceClassification) :
    type_of% @PoincareConjecture.poincare_conjecture.variants.dimension_two :=
  sphereClassificationSuffices (classifyQuotients h)

#print axioms publishedClassificationImpliesPoincare
