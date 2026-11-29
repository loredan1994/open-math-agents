import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# A triangulated chart patch and the union of two triangulated neighborhoods

A compact concentric core has a finite triangle neighborhood whose faces meet the
manifold boundary in exposed edges or vertices. The second lemma asks whether
two independently triangulated compact neighborhoods can be fitted together
on their overlap. It applies to any two such neighborhoods.
-/
open Set Topology
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 M],
  let E := EuclideanSpace ℝ (Fin 2)
  let D (b : Bool) := if b then {p ∈ Metric.ball (0 : E) 1 | 0 ≤ p 0} else Metric.ball (0 : E) 1
  let Core (K : Set M) := ∃ (b : Bool) (U : Set M) (_ : IsOpen U) (h : U ≃ₜ D b),
    (∀ y : U, y.1 ∈ (modelWithCornersEuclideanHalfSpace 2).boundary M ↔
      b = true ∧ (h y).1 0 = 0) ∧
    K = Subtype.val '' {y : U | (h y).1 ∈ Metric.closedBall 0 (1 / 2)}
  let X (V : Type) [Fintype V] (F : Finset (Finset V)) :=
    {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0}
  let Regular (V : Type) [Fintype V] (F : Finset (Finset V)) (e : X V F → M) :=
    ∀ t ∈ F, ∃ b : Finset V, b ⊆ t ∧ b.card ≤ 2 ∧ ∀ x, (∀ v ∉ t, x.1 v = 0) →
      (e x ∈ (modelWithCornersEuclideanHalfSpace 2).boundary M ↔ ∀ v ∉ b, x.1 v = 0)
  let Absorbed (A : Set M) := IsCompact A ∧
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (F : Finset (Finset V)) (e : X V F → M),
      (∀ t ∈ F, t.card = 3) ∧ IsEmbedding e ∧ A ⊆ interior (Set.range e) ∧
      (∀ d ∈ F.biUnion (fun t => t.powersetCard 2), (F.filter (d ⊆ ·)).card ≤ 2) ∧ Regular V F e
  ∀ K, Core K → Absorbed K

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 M],
  let X (V : Type) [Fintype V] (F : Finset (Finset V)) :=
    {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0}
  let Regular (V : Type) [Fintype V] (F : Finset (Finset V)) (e : X V F → M) :=
    ∀ t ∈ F, ∃ b : Finset V, b ⊆ t ∧ b.card ≤ 2 ∧ ∀ x, (∀ v ∉ t, x.1 v = 0) →
      (e x ∈ (modelWithCornersEuclideanHalfSpace 2).boundary M ↔ ∀ v ∉ b, x.1 v = 0)
  let Absorbed (A : Set M) := IsCompact A ∧
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (F : Finset (Finset V)) (e : X V F → M),
      (∀ t ∈ F, t.card = 3) ∧ IsEmbedding e ∧ A ⊆ interior (Set.range e) ∧
      (∀ d ∈ F.biUnion (fun t => t.powersetCard 2), (F.filter (d ⊆ ·)).card ≤ 2) ∧ Regular V F e
  ∀ A K, Absorbed A → Absorbed K →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (F G : Finset (Finset V))
      (f : X V F → M) (g : X V G → M),
      (∀ t ∈ F ∪ G, t.card = 3) ∧ IsEmbedding f ∧ IsEmbedding g ∧
      (∀ x y, x.1 = y.1 ↔ f x = g y) ∧ Regular V F f ∧ Regular V G g ∧
      A ∪ K ⊆ interior (Set.range f ∪ Set.range g)

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1.H1 := by
  intro patch join M top haus conn comp atlas manifold
  dsimp only
  intro A K hA hK
  have localPatch := patch M K hK
  exact ⟨localPatch.1, join M A K hA localPatch⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R1
