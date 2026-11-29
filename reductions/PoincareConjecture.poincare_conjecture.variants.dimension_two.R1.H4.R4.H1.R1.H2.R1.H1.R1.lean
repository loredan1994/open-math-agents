import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1
import Mathlib

/-!
# Connect the triangle adjacency graph, then join triangles across a spanning tree

Two listed triangles are adjacent precisely when they share two vertices. Connectivity of the
dual graph ensures that face gluing can start at any triangle and visit the entire triangulation.
-/

open Set Topology
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1

/-- The faces of a triangulated compact surface are connected across common edges. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 M],
    ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Finset (Finset V)),
    (∀ t ∈ F, t.card = 3) →
    Nonempty ({x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0} ≃ₜ M) →
    ∀ f g : {t : Finset V // t ∈ F},
      Relation.ReflTransGen (fun a b : {t : Finset V // t ∈ F} =>
        ∃ e : Finset V, e.card = 2 ∧ e ⊆ a.1 ∧ e ⊆ b.1) f g

/-- The triangles containing a fixed vertex are connected across edges containing that vertex. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 M],
    ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Finset (Finset V)),
    (∀ t ∈ F, t.card = 3) →
    Nonempty ({x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0} ≃ₜ M) →
    ∀ (v : V) (f g : {t : Finset V // t ∈ F}), v ∈ f.1 → v ∈ g.1 →
      Relation.ReflTransGen (fun a b : {t : Finset V // t ∈ F} =>
        ∃ e : Finset V, e.card = 2 ∧ v ∈ e ∧ e ⊆ a.1 ∧ e ⊆ b.1) f g

/-- A triangulation with connected dual graph can be cut to a single signed polygon. -/
def H3 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (r : ℝ) : D := ⟨Real.fourierChar r, (Real.fourierChar r).2.le⟩
  let Q (w : List (ℕ × Bool)) := Quot (fun a b : D =>
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, a = z ((i+t)/w.length) ∧
      b = z ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length))
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 M],
    ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Finset (Finset V)),
    (∀ t ∈ F, t.card = 3) →
    Nonempty ({x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0} ≃ₜ M) →
    (∀ f g : {t : Finset V // t ∈ F},
      Relation.ReflTransGen (fun a b : {t : Finset V // t ∈ F} =>
        ∃ e : Finset V, e.card = 2 ∧ e ⊆ a.1 ∧ e ⊆ b.1) f g) →
    (∀ (v : V) (f g : {t : Finset V // t ∈ F}), v ∈ f.1 → v ∈ g.1 →
      Relation.ReflTransGen (fun a b : {t : Finset V // t ∈ F} =>
        ∃ e : Finset V, e.card = 2 ∧ v ∈ e ∧ e ⊆ a.1 ∧ e ⊆ b.1) f g) →
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    ∃ w : List (ℕ × Bool), w ≠ [] ∧
      (∀ e, (w.filter (fun s => s.1 == e)).length ≤ 2) ∧ Nonempty (M ≃ₜ Q w)

theorem main : H1 → H2 → H3 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1.H1 := by
  intro connected stars cut M _ _ _ _ _ _ V _ _ F cards carrier
  exact cut M V F cards carrier (connected M V F cards carrier) (stars M V F cards carrier)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1
