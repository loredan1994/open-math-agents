import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
# Edge incidence and cutting the polygon

The local topology bounds the number of triangles incident to an edge. Once this
bound is known, selecting a dual spanning tree uses only the finite face family.
-/
open Set
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-- Surface neighborhoods force every abstract edge to lie in at most two triangles. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 M],
    ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Finset (Finset V)),
    let T := {f : Finset V // f ∈ F}
    let C (f : T) := {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∀ v ∉ f.1, x v = 0}
    let G := Quot (fun a b : Σ f : T, C f => a.2.1 = b.2.1 ∧
      ∃ e : Finset V, e.card = 2 ∧ e ⊆ a.1.1 ∧ e ⊆ b.1.1)
    (∀ t ∈ F, t.card = 3) → Nonempty (G ≃ₜ M) →
    (∀ (v : V) (f g : {t : Finset V // t ∈ F}), v ∈ f.1 → v ∈ g.1 →
      Relation.ReflTransGen (fun a b : {t : Finset V // t ∈ F} =>
        ∃ e : Finset V, e.card = 2 ∧ v ∈ e ∧ e ⊆ a.1 ∧ e ⊆ b.1) f g) →
    ∀ e : Finset V, e.card = 2 → (F.filter (fun t => e ⊆ t)).card ≤ 2

/-- Cut a finite dual-connected family of edge-glued triangles along a spanning tree. -/
def H2 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (r : ℝ) : D := ⟨Real.fourierChar r, (Real.fourierChar r).2.le⟩
  let Q (w : List (ℕ × Bool)) := Quot (fun a b : D =>
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, a = z ((i+t)/w.length) ∧
      b = z ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length))
    ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Finset (Finset V)),
    let T := {f : Finset V // f ∈ F}
    let C (f : T) := {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∀ v ∉ f.1, x v = 0}
    let G := Quot (fun a b : Σ f : T, C f => a.2.1 = b.2.1 ∧
      ∃ e : Finset V, e.card = 2 ∧ e ⊆ a.1.1 ∧ e ⊆ b.1.1)
    (∀ t ∈ F, t.card = 3) → F.Nonempty →
    (∀ e : Finset V, e.card = 2 → (F.filter (fun t => e ⊆ t)).card ≤ 2) →
    (∀ f g : {t : Finset V // t ∈ F},
      Relation.ReflTransGen (fun a b : {t : Finset V // t ∈ F} =>
        ∃ e : Finset V, e.card = 2 ∧ e ⊆ a.1 ∧ e ⊆ b.1) f g) →
    Nonempty (G ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    ∃ w : List (ℕ × Bool), w ≠ [] ∧
      (∀ e, (w.filter (fun s => s.1 == e)).length ≤ 2) ∧ Nonempty (G ≃ₜ Q w)


theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro valence cut M _ _ _ _ _ _ V _ _ F T C G cards carrier dual stars
  obtain ⟨e⟩ := carrier
  have hn : F.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    obtain ⟨y,hy⟩ := Quot.exists_rep (e.symm x)
    exact ⟨y.1.1,y.1.2⟩
  rcases cut V F cards hn (valence M V F cards ⟨e⟩ stars) dual with sphere | ⟨w,hw,hcap,⟨k⟩⟩
  · exact Or.inl (sphere.map (fun k => e.symm.trans k))
  · exact Or.inr ⟨w,hw,hcap,⟨e.symm.trans k⟩⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
