import ClassificationOfSurfaces.EvalStatement
import PublishedBridge

/-! Two-dimensional Poincaré using the formalized compact-surface classification. -/

theorem dimensionTwoPoincare :
    type_of% @PoincareConjecture.poincare_conjecture.variants.dimension_two :=
  publishedClassificationImpliesPoincare
    (fun S _ _ _ _ _ _ => LeanEval.Topology.ClassificationOfSurfaces.classification_of_surfaces S)

example : type_of% @_root_.PoincareConjecture.poincare_conjecture.variants.dimension_two :=
  @_root_.dimensionTwoPoincare

#print axioms dimensionTwoPoincare
