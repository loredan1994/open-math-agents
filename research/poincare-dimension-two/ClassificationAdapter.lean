import Polygon

/-! Adapter from the external surface classification theorem to the desk's exact input. -/
noncomputable section
open Topology Set Complex LeanEval.Topology.ClassificationOfSurfaces

def PublishedSurfaceClassification : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S],
    Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    ∃ p n, ((1 ≤ p ∨ 1 ≤ n) ∧ Nonempty (S ≃ₜ Quot (OrientableRel p n))) ∨
      (1 ≤ p ∧ Nonempty (S ≃ₜ Quot (NonOrientableRel p n)))

open OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4 in
theorem classifyQuotients (h : PublishedSurfaceClassification) : H1 := by
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let R (o : Bool) (p n : ℕ) (u v : D) :=
    let d : ℝ := (if o then 4 else 2) * p + 3 * n
    let edge (s t : ℝ) := u = z (s / d) ∧ v = z (t / d)
    (∃ (i : Fin p) (x : Icc (0 : ℝ) 1), if o then
        edge (4 * i + x) (4 * i + 3 - x) ∨ edge (4 * i + 1 + x) (4 * i + 4 - x)
      else edge (2 * i + x) (2 * i + 1 + x)) ∨
      ∃ (i : Fin n) (x : Icc (0 : ℝ) 1), edge (-(3 * i + x)) (-(3 * i + 3 - x))
  change ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 M], Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨ ∃ (o : Bool) (p n : ℕ), (1 ≤ p ∨ o = true ∧ 1 ≤ n) ∧ Nonempty (M ≃ₜ Quot (R o p n))
  intro M _ _ _ _ _ _
  rcases h M with hs | ⟨p,n, ⟨hp,⟨g⟩⟩ | ⟨hp,⟨g⟩⟩⟩
  · exact Or.inl hs
  · have e : Quot (R true p n) ≃ₜ Quot (OrientableRel p n) := by
      apply Homeomorph.Quot.congrRight
      intro u v
      constructor
      · rintro (⟨i,x,h⟩ | ⟨i,x,rfl,rfl⟩)
        · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact OrientableRel.a x i
          · exact OrientableRel.b x i
        · exact OrientableRel.c x i
      · intro hrel
        cases hrel with
        | a x i => exact Or.inl ⟨i,x,Or.inl ⟨rfl,rfl⟩⟩
        | b x i => exact Or.inl ⟨i,x,Or.inr ⟨rfl,rfl⟩⟩
        | c x i => exact Or.inr ⟨i,x,rfl,rfl⟩
    exact Or.inr ⟨true,p,n,hp.imp_right (fun hn => ⟨rfl,hn⟩),⟨g.trans e.symm⟩⟩
  · have e : Quot (R false p n) ≃ₜ Quot (NonOrientableRel p n) := by
      apply Homeomorph.Quot.congrRight
      intro u v
      constructor
      · rintro (⟨i,x,rfl,rfl⟩ | ⟨i,x,rfl,rfl⟩)
        · exact NonOrientableRel.a x i
        · exact NonOrientableRel.c x i
      · intro hrel
        cases hrel with
        | a x i => exact Or.inl ⟨i,x,rfl,rfl⟩
        | c x i => exact Or.inr ⟨i,x,rfl,rfl⟩
    exact Or.inr ⟨false,p,n,Or.inl hp,⟨g.trans e.symm⟩⟩
