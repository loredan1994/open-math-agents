import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Present a triangulated surface by gluing triangle copies along their shared edges

The first step replaces the barycentric carrier by a quotient of the disjoint copies of its faces.
Points with support at a single vertex are identified through the connected star of that vertex.
The remaining cut concerns only this space of edge-glued triangles.
-/
open Set Topology
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1

/-- The edge-glued face copies realize the barycentric carrier for a family with connected stars. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Finset (Finset V)),
  let T := {f : Finset V // f ∈ F}
  let C (f : T) := {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∀ v ∉ f.1, x v = 0}
  let G := Quot (fun a b : Σ f : T, C f => a.2.1 = b.2.1 ∧
    ∃ e : Finset V, e.card = 2 ∧ e ⊆ a.1.1 ∧ e ⊆ b.1.1)
  (∀ (v : V) (f g : {t : Finset V // t ∈ F}), v ∈ f.1 → v ∈ g.1 →
      Relation.ReflTransGen (fun a b : {t : Finset V // t ∈ F} =>
        ∃ e : Finset V, e.card = 2 ∧ v ∈ e ∧ e ⊆ a.1 ∧ e ⊆ b.1) f g) →
  Nonempty (G ≃ₜ {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0})

/-- An edge-glued surface with connected face and vertex-star graphs has a signed polygon. -/
def H2 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (r : ℝ) : D := ⟨Real.fourierChar r, (Real.fourierChar r).2.le⟩
  let Q (w : List (ℕ × Bool)) := Quot (fun a b : D =>
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, a = z ((i+t)/w.length) ∧
      b = z ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length))
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 M],
    ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Finset (Finset V)),
    let T := {f : Finset V // f ∈ F}
    let C (f : T) := {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∀ v ∉ f.1, x v = 0}
    let G := Quot (fun a b : Σ f : T, C f => a.2.1 = b.2.1 ∧
      ∃ e : Finset V, e.card = 2 ∧ e ⊆ a.1.1 ∧ e ⊆ b.1.1)
    (∀ t ∈ F, t.card = 3) →
    Nonempty (G ≃ₜ M) →
    (∀ f g : {t : Finset V // t ∈ F},
      Relation.ReflTransGen (fun a b : {t : Finset V // t ∈ F} =>
        ∃ e : Finset V, e.card = 2 ∧ e ⊆ a.1 ∧ e ⊆ b.1) f g) →
    (∀ (v : V) (f g : {t : Finset V // t ∈ F}), v ∈ f.1 → v ∈ g.1 →
      Relation.ReflTransGen (fun a b : {t : Finset V // t ∈ F} =>
        ∃ e : Finset V, e.card = 2 ∧ v ∈ e ∧ e ⊆ a.1 ∧ e ⊆ b.1) f g) →
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    ∃ w : List (ℕ × Bool), w ≠ [] ∧
      (∀ e, (w.filter (fun s => s.1 == e)).length ≤ 2) ∧ Nonempty (M ≃ₜ Q w)

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1.H3 := by
  intro pieces cut M _ _ _ _ _ _ V _ _ F cards carrier dual stars
  obtain ⟨e⟩ := pieces V F stars
  exact cut M V F cards (carrier.map fun c => e.trans c) dual stars

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1
