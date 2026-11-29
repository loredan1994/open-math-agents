import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1
import Mathlib

/-!
# Absorbing a single regular chart core

The geometric construction places two finite triangle meshes on a shared vertex set. Their embeddings agree precisely at equal barycentric coordinates. Closed-set pasting gives an embedding of the union. The two-dimensional local valence bound preserves the surface invariant for the next chart.
-/
open Set Topology
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1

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
  ∀ A K, Absorbed A → Core K → IsCompact K ∧
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (F G : Finset (Finset V))
      (f : X V F → M) (g : X V G → M),
      (∀ t ∈ F ∪ G, t.card = 3) ∧ IsEmbedding f ∧ IsEmbedding g ∧
      (∀ x y, x.1 = y.1 ↔ f x = g y) ∧ Regular V F f ∧ Regular V G g ∧
      A ∪ K ⊆ interior (Set.range f ∪ Set.range g)

def H2 : Prop :=
  let X (V : Type) [Fintype V] (F : Finset (Finset V)) :=
    {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0}
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] (V : Type) [Fintype V] [DecidableEq V]
    (F G : Finset (Finset V)) (f : X V F → M) (g : X V G → M),
    IsEmbedding f → IsEmbedding g → (∀ x y, x.1 = y.1 ↔ f x = g y) →
    ∃ h : X V (F ∪ G) → M, IsEmbedding h ∧ Set.range h = Set.range f ∪ Set.range g ∧
      (∀ x y, x.1 = y.1 → h x = f y) ∧ (∀ x y, x.1 = y.1 → h x = g y)

def H3 : Prop :=
  let X (V : Type) [Fintype V] (F : Finset (Finset V)) :=
    {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0}
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    (V : Type) [Fintype V] [DecidableEq V] (F : Finset (Finset V)) (f : X V F → M),
    (∀ t ∈ F, t.card = 3) → IsEmbedding f →
    ∀ d : Finset V, d.card = 2 → (F.filter (d ⊆ ·)).card ≤ 2

theorem main : H1 → H2 → H3 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1.H2 := by
  intro weld paste valence M _ _ _ _ _ _
  classical
  let E : Type := EuclideanSpace ℝ (Fin 2)
  let D (b : Bool) : Set E := if b then {p ∈ Metric.ball (0 : E) 1 | 0 ≤ p 0} else Metric.ball (0 : E) 1
  let Core (K : Set M) : Prop := ∃ (b : Bool) (U : Set M) (_ : IsOpen U) (h : U ≃ₜ D b),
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
  change ∀ A K : Set M, Absorbed A → Core K → Absorbed (A ∪ K)
  intro A K hA hK
  obtain ⟨compactK, V, finite, dec, F, G, f, g, card, hf, hg, agree, rF, rG, cover⟩ :=
    weld M A K hA hK
  letI : Fintype V := finite
  letI : DecidableEq V := dec
  obtain ⟨h, hh, hrange, left, right⟩ := paste M V F G f g hf hg agree
  refine ⟨hA.1.union compactK, V, finite, dec, F ∪ G, h, card, hh, ?_, ?_, ?_⟩
  · rwa [hrange]
  · intro d hd
    obtain ⟨t, _, hdt⟩ := Finset.mem_biUnion.mp hd
    exact valence M V (F ∪ G) h card hh d (Finset.mem_powersetCard.mp hdt).2
  · intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨b, hb, hc, hreg⟩ := rF t ht
      refine ⟨b, hb, hc, ?_⟩
      intro x hxt
      let y : X V F := ⟨x.1, x.2.1, t, ht, hxt⟩
      rw [left x y rfl]
      exact hreg y hxt
    · obtain ⟨b, hb, hc, hreg⟩ := rG t ht
      refine ⟨b, hb, hc, ?_⟩
      intro x hxt
      let y : X V G := ⟨x.1, x.2.1, t, ht, hxt⟩
      rw [right x y rfl]
      exact hreg y hxt

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1
