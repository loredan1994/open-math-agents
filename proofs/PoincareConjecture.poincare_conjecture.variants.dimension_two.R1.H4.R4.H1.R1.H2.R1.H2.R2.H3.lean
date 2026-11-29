import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R2
import Mathlib

/-! Canonical polygonal representatives, including spheres and surfaces with boundary. The sphere realization uses the ClassificationOfSurfaces contributors’ Apache-2.0 formalization at e3c7230fe78d7b056a415d9ecae6f77887046b32. -/


/-!
# Gather a repeated oriented side of a signed polygon
Adapted from mccorvie/classification-of-surfaces at e3c7230fe78d7b056a415d9ecae6f77887046b32.
Copyright (c) 2026 ClassificationOfSurfaces contributors. Licensed under Apache-2.0.
-/

/- ClassificationOfSurfaces.CellComplex -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
structure SurfaceCellComplex where
  Face : Type
  Dart : Type
  Vertex : Type
  faceFintype : Fintype Face
  dartFintype : Fintype Dart
  vertexFintype : Fintype Vertex
  inv : Dart ≃ Dart
  source : Dart → Vertex
  target : Dart → Vertex
  boundary : Face → List Dart
  inv_involutive : ∀ d, inv (inv d) = d
  inv_source : ∀ d, source (inv d) = target d
  inv_target : ∀ d, target (inv d) = source d
instance (T : SurfaceCellComplex) : Fintype T.Face := T.faceFintype
instance (T : SurfaceCellComplex) : Fintype T.Dart := T.dartFintype
instance (T : SurfaceCellComplex) : Fintype T.Vertex := T.vertexFintype
namespace SurfaceCellComplex
def faceBoundaryLength (K : SurfaceCellComplex) (f : K.Face) : ℕ :=
  (K.boundary f).length
abbrev BoundaryOccurrence (K : SurfaceCellComplex) :=
  Σ f : K.Face, Fin (K.boundary f).length
def BoundaryOccurrence.dart {K : SurfaceCellComplex} (o : K.BoundaryOccurrence) : K.Dart :=
  (K.boundary o.1).get o.2
def SameEdge (K : SurfaceCellComplex) (d e : K.Dart) : Prop :=
  e = d ∨ e = K.inv d
def Occurs (K : SurfaceCellComplex) (d : K.Dart) (o : K.BoundaryOccurrence) : Prop :=
  K.SameEdge d o.dart
def OccursExactlyOnce (K : SurfaceCellComplex) (d : K.Dart) : Prop :=
  ∃ o, K.Occurs d o ∧ ∀ o', K.Occurs d o' → o' = o
def OccursExactlyTwice (K : SurfaceCellComplex) (d : K.Dart) : Prop :=
  ∃ o₁ o₂, o₁ ≠ o₂ ∧ K.Occurs d o₁ ∧ K.Occurs d o₂ ∧
    ∀ o, K.Occurs d o → o = o₁ ∨ o = o₂
def IsBoundaryDart (K : SurfaceCellComplex) (d : K.Dart) : Prop :=
  K.OccursExactlyOnce d
def IsSurfaceValid (K : SurfaceCellComplex) : Prop :=
  Nonempty K.Face ∧
    (∀ f g, (K.boundary f).IsRotated (K.boundary g) → f = g) ∧
    (∀ d, K.inv d ≠ d) ∧
    ∀ d, K.OccursExactlyOnce d ∨ K.OccursExactlyTwice d
namespace IsSurfaceValid
end IsSurfaceValid
inductive SignedDart (α : Type*) where
  | pos : α → SignedDart α
  | neg : α → SignedDart α
deriving DecidableEq, Repr, Fintype
namespace SignedDart
def flip {α : Type*} : SignedDart α → SignedDart α
  | pos a => neg a
  | neg a => pos a
@[simp] theorem flip_flip {α : Type*} (d : SignedDart α) : flip (flip d) = d := by
  cases d <;> rfl
def flipEquiv (α : Type*) : SignedDart α ≃ SignedDart α where
  toFun := flip
  invFun := flip
  left_inv := flip_flip
  right_inv := flip_flip
end SignedDart
abbrev sphere : SurfaceCellComplex where
  Face := Bool
  Dart := SignedDart PUnit
  Vertex := PUnit
  faceFintype := inferInstance
  dartFintype := inferInstance
  vertexFintype := inferInstance
  inv := SignedDart.flipEquiv PUnit
  source := fun _ => PUnit.unit
  target := fun _ => PUnit.unit
  boundary := fun
    | false => [SignedDart.pos PUnit.unit]
    | true => [SignedDart.neg PUnit.unit]
  inv_involutive := SignedDart.flip_flip
  inv_source := by
    intro d
    rfl
  inv_target := by
    intro d
    rfl
theorem sphere_isSurfaceValid : sphere.IsSurfaceValid := by
  refine ⟨⟨false⟩, ?_, ?_, ?_⟩
  · intro f g hfg
    cases f <;> cases g
    · rfl
    · simp [sphere] at hfg
    · simp [sphere] at hfg
    · rfl
  · intro d
    cases d <;> intro hd <;> cases hd
  · intro d
    right
    let o₀ : sphere.BoundaryOccurrence :=
      ⟨false, ⟨0, by simp [sphere]⟩⟩
    let o₁ : sphere.BoundaryOccurrence :=
      ⟨true, ⟨0, by simp [sphere]⟩⟩
    refine ⟨o₀, o₁, ?_, ?_, ?_, ?_⟩
    · intro h; exact Bool.noConfusion (congrArg (fun o : sphere.BoundaryOccurrence => o.1) h)
    · cases d with
      | pos e =>
          cases e
          exact Or.inl rfl
      | neg e =>
          cases e
          exact Or.inr rfl
    · cases d with
      | pos e =>
          cases e
          exact Or.inr rfl
      | neg e =>
          cases e
          exact Or.inl rfl
    · rintro ⟨f, i⟩ _hi
      cases f
      · left
        change Fin 1 at i
        have hi : i = 0 := Fin.eq_zero i
        subst i
        rfl
      · right
        change Fin 1 at i
        have hi : i = 0 := Fin.eq_zero i
        subst i
        rfl
end SurfaceCellComplex
namespace FiniteSurfaceTriangulation
variable {S : Type*} [TopologicalSpace S]
end FiniteSurfaceTriangulation
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.PolygonalQuotient -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
structure PolygonCell (_n : ℕ) where
  val : ℂ
  property : val ∈ Metric.closedBall (0 : ℂ) 1
namespace PolygonCell
instance (n : ℕ) : CoeOut (PolygonCell n) ℂ :=
  ⟨val⟩
theorem ext {n : ℕ} {x y : PolygonCell n} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  simp_all
noncomputable instance (n : ℕ) : TopologicalSpace (PolygonCell n) :=
  TopologicalSpace.induced val inferInstance
theorem continuous_val {n : ℕ} : Continuous (fun x : PolygonCell n => x.val) :=
  continuous_induced_dom
def ofCircle (n : ℕ) : C(Circle, PolygonCell n) where
  toFun z := ⟨z, by
    rw [Metric.mem_closedBall]
    exact z.property.le⟩
  continuous_toFun := continuous_induced_rng.2 continuous_subtype_val
noncomputable def sideAngle {n : ℕ} (i : Fin n) (t : unitInterval) : ℝ :=
  2 * Real.pi * ((i.val : ℝ) + t) / n
theorem continuous_sideAngle {n : ℕ} (i : Fin n) : Continuous (sideAngle i) := by
  unfold sideAngle
  fun_prop
noncomputable def side {n : ℕ} (i : Fin n) : C(unitInterval, PolygonCell n) where
  toFun t := ofCircle n (Circle.exp (sideAngle i t))
  continuous_toFun :=
    (ofCircle n).continuous.comp (Circle.exp.continuous.comp (continuous_sideAngle i))
theorem side_mem_sphere {n : ℕ} (i : Fin n) (t : unitInterval) :
    (side i t : ℂ) ∈ Metric.sphere 0 1 := by
  exact (Circle.exp (sideAngle i t)).property
theorem exists_side_eq_of_mem_sphere {n : ℕ} (hn : 0 < n) (x : PolygonCell n)
    (hx : (x : ℂ) ∈ Metric.sphere 0 1) :
    ∃ i : Fin n, ∃ t : unitInterval, side i t = x := by
  let z : Circle := ⟨x.val, hx⟩
  obtain ⟨θ, hθ, hθeq⟩ :=
    Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos z.val.arg
  have hθz : Circle.exp θ = z := hθeq.symm.trans (Circle.exp_arg z)
  let r : ℝ := θ * n / (2 * Real.pi)
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    exact div_nonneg (mul_nonneg hθ.1 (Nat.cast_nonneg n)) Real.two_pi_pos.le
  have hr_lt : r < n := by
    dsimp [r]
    rw [div_lt_iff₀ Real.two_pi_pos]
    exact (mul_lt_mul_of_pos_right hθ.2 (Nat.cast_pos.2 hn)).trans_eq (mul_comm _ _)
  let i : Fin n := ⟨⌊r⌋₊, (Nat.floor_lt hr_nonneg).2 hr_lt⟩
  let t : unitInterval := ⟨r - ⌊r⌋₊, sub_nonneg.2 (Nat.floor_le hr_nonneg), by
    have ht : r - (⌊r⌋₊ : ℝ) < 1 := by
      rw [sub_lt_iff_lt_add]
      simpa only [add_comm] using Nat.lt_floor_add_one r
    exact ht.le⟩
  refine ⟨i, t, ?_⟩
  apply PolygonCell.ext
  change (Circle.exp (sideAngle i t) : ℂ) = x.val
  have hangle : sideAngle i t = θ := by
    dsimp [sideAngle, i, t, r]
    field_simp [hn.ne', Real.pi_ne_zero]
    ring
  rw [hangle, hθz]
end PolygonCell
namespace PolygonGluing
universe u
abbrev PreRealization (Face : Type u) (sideCount : Face → ℕ) : Type u :=
  Σ f, PolygonCell (sideCount f)
structure Side (Face : Type u) (sideCount : Face → ℕ) where
  face : Face
  index : Fin (sideCount face)
namespace Side
noncomputable def point {Face : Type u} {sideCount : Face → ℕ}
    (s : Side Face sideCount) (t : unitInterval) : PreRealization Face sideCount :=
  ⟨s.face, PolygonCell.side s.index t⟩
end Side
inductive ParameterDirection where
  | same
  | opposite
deriving DecidableEq, Repr
namespace ParameterDirection
def homeomorph : ParameterDirection → (unitInterval ≃ₜ unitInterval)
  | same => Homeomorph.refl unitInterval
  | opposite => unitInterval.symmHomeomorph
end ParameterDirection
structure Identification (Face : Type u) (sideCount : Face → ℕ) where
  source : Side Face sideCount
  target : Side Face sideCount
  direction : ParameterDirection
namespace Identification
def parameter {Face : Type u} {sideCount : Face → ℕ}
    (identification : Identification Face sideCount) : unitInterval ≃ₜ unitInterval :=
  identification.direction.homeomorph
end Identification
inductive Generator {Face : Type u} {sideCount : Face → ℕ}
    (identifications : Set (Identification Face sideCount)) :
    PreRealization Face sideCount → PreRealization Face sideCount → Prop
  | glue (identification : Identification Face sideCount)
      (h : identification ∈ identifications) (t : unitInterval) :
      Generator identifications (identification.source.point t)
        (identification.target.point (identification.parameter t))
def setoid {Face : Type u} {sideCount : Face → ℕ}
    (identifications : Set (Identification Face sideCount)) :
    Setoid (PreRealization Face sideCount) :=
  Relation.EqvGen.setoid (Generator identifications)
theorem related_of_mem {Face : Type u} {sideCount : Face → ℕ}
    {identifications : Set (Identification Face sideCount)}
    (identification : Identification Face sideCount) (h : identification ∈ identifications)
    (t : unitInterval) :
    setoid identifications (identification.source.point t)
      (identification.target.point (identification.parameter t)) :=
  Relation.EqvGen.rel _ _ (Generator.glue identification h t)
abbrev Realization {Face : Type u} {sideCount : Face → ℕ}
    (identifications : Set (Identification Face sideCount)) : Type u :=
  Quotient (setoid identifications)
def mk {Face : Type u} {sideCount : Face → ℕ}
    (identifications : Set (Identification Face sideCount)) :
    PreRealization Face sideCount → Realization identifications :=
  @Quotient.mk' _ (setoid identifications)
noncomputable def realizationCongr
    {Face₁ : Type u} {sideCount₁ : Face₁ → ℕ}
    {Face₂ : Type u} {sideCount₂ : Face₂ → ℕ}
    {identifications₁ : Set (Identification Face₁ sideCount₁)}
    {identifications₂ : Set (Identification Face₂ sideCount₂)}
    (e : PreRealization Face₁ sideCount₁ ≃ₜ PreRealization Face₂ sideCount₂)
    (h : ∀ x y, setoid identifications₁ x y ↔ setoid identifications₂ (e x) (e y)) :
    Realization identifications₁ ≃ₜ Realization identifications₂ :=
  Homeomorph.Quotient.congr e h
end PolygonGluing
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.CellComplexQuotient -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace SurfaceCellComplex
abbrev occurrenceDart (K : SurfaceCellComplex) (o : K.BoundaryOccurrence) : K.Dart :=
  o.dart
def occurrenceSide (K : SurfaceCellComplex) (o : K.BoundaryOccurrence) :
    PolygonGluing.Side K.Face K.faceBoundaryLength :=
  ⟨o.1, o.2⟩
structure BoundaryPairing (K : SurfaceCellComplex) where
  source : K.BoundaryOccurrence
  target : K.BoundaryOccurrence
  source_ne_target : source ≠ target
  source_not_boundary : ¬K.IsBoundaryDart (K.occurrenceDart source)
  target_not_boundary : ¬K.IsBoundaryDart (K.occurrenceDart target)
  direction : PolygonGluing.ParameterDirection
  compatible :
    match direction with
    | .same => K.occurrenceDart target = K.occurrenceDart source
    | .opposite => K.occurrenceDart target = K.inv (K.occurrenceDart source)
structure OccurrencePairingValid (K : SurfaceCellComplex) : Prop where
  surface_valid : K.IsSurfaceValid
  face_boundary_nonempty : ∀ f, 0 < K.faceBoundaryLength f
namespace OccurrencePairingValid
end OccurrencePairingValid
namespace SignedDart
def edgeName {Edge : Type} : SignedDart Edge → Edge
  | pos e => e
  | neg e => e
end SignedDart
def wordEdgeOccurrences {Edge : Type} [DecidableEq Edge]
    (word : List (SignedDart Edge)) (e : Edge) : Finset (Fin word.length) :=
  Finset.univ.filter fun i ↦ SignedDart.edgeName (word.get i) = e
namespace BoundaryPairing
def identification {K : SurfaceCellComplex} (pairing : K.BoundaryPairing) :
    PolygonGluing.Identification K.Face K.faceBoundaryLength where
  source := K.occurrenceSide pairing.source
  target := K.occurrenceSide pairing.target
  direction := pairing.direction
end BoundaryPairing
def polygonalIdentifications (K : SurfaceCellComplex) (_valid : K.OccurrencePairingValid) :
    Set (PolygonGluing.Identification K.Face K.faceBoundaryLength) :=
  Set.range BoundaryPairing.identification
@[simp]
theorem pairing_identification_mem {K : SurfaceCellComplex} (valid : K.OccurrencePairingValid)
    (pairing : K.BoundaryPairing) :
    pairing.identification ∈ K.polygonalIdentifications valid :=
  ⟨pairing, rfl⟩
theorem mem_polygonalIdentifications_iff_exists_occurrences
    {K : SurfaceCellComplex} (valid : K.OccurrencePairingValid)
    (identification : PolygonGluing.Identification K.Face K.faceBoundaryLength) :
    identification ∈ K.polygonalIdentifications valid ↔
      ∃ source target : K.BoundaryOccurrence,
        identification.source = K.occurrenceSide source ∧
        identification.target = K.occurrenceSide target ∧
        source ≠ target ∧
        ¬K.IsBoundaryDart (K.occurrenceDart source) ∧
        ¬K.IsBoundaryDart (K.occurrenceDart target) ∧
        match identification.direction with
        | .same => K.occurrenceDart target = K.occurrenceDart source
        | .opposite => K.occurrenceDart target = K.inv (K.occurrenceDart source) := by
  constructor
  · rintro ⟨pairing, rfl⟩
    exact ⟨pairing.source, pairing.target, rfl, rfl, pairing.source_ne_target,
      pairing.source_not_boundary, pairing.target_not_boundary, pairing.compatible⟩
  · rintro ⟨source, target, hsource, htarget, hne, hsourceBoundary, htargetBoundary,
      hcompatible⟩
    let pairing : K.BoundaryPairing := {
      source := source
      target := target
      source_ne_target := hne
      source_not_boundary := hsourceBoundary
      target_not_boundary := htargetBoundary
      direction := identification.direction
      compatible := hcompatible
    }
    refine ⟨pairing, ?_⟩
    rcases identification with ⟨identificationSource, identificationTarget,
      identificationDirection⟩
    change identificationSource = K.occurrenceSide source at hsource
    change identificationTarget = K.occurrenceSide target at htarget
    subst identificationSource
    subst identificationTarget
    rfl
def swapIdentification {K : SurfaceCellComplex}
    (identification : PolygonGluing.Identification K.Face K.faceBoundaryLength) :
    PolygonGluing.Identification K.Face K.faceBoundaryLength where
  source := identification.target
  target := identification.source
  direction := identification.direction
theorem swapIdentification_mem_polygonalIdentifications
    {K : SurfaceCellComplex} (valid : K.OccurrencePairingValid)
    {identification : PolygonGluing.Identification K.Face K.faceBoundaryLength}
    (hidentification : identification ∈ K.polygonalIdentifications valid) :
    swapIdentification identification ∈ K.polygonalIdentifications valid := by
  rw [mem_polygonalIdentifications_iff_exists_occurrences] at hidentification ⊢
  rcases hidentification with
    ⟨source, target, hsource, htarget, hne, hsourceBoundary, htargetBoundary,
      hcompatible⟩
  refine ⟨target, source, htarget, hsource, hne.symm, htargetBoundary,
    hsourceBoundary, ?_⟩
  cases hdirection : identification.direction with
  | same =>
      simp only [swapIdentification, hdirection] at hcompatible ⊢
      exact hcompatible.symm
  | opposite =>
      simp only [swapIdentification, hdirection] at hcompatible ⊢
      have hinv := congrArg K.inv hcompatible
      simpa only [K.inv_involutive] using hinv.symm
abbrev PolygonalPreRealization (K : SurfaceCellComplex) : Type :=
  PolygonGluing.PreRealization K.Face K.faceBoundaryLength
abbrev PolygonalGluingRel (K : SurfaceCellComplex) (valid : K.OccurrencePairingValid) :
    Setoid K.PolygonalPreRealization :=
  PolygonGluing.setoid (K.polygonalIdentifications valid)
abbrev PolygonalRealization (K : SurfaceCellComplex) (valid : K.OccurrencePairingValid) : Type :=
  PolygonGluing.Realization (K.polygonalIdentifications valid)
def polygonalMk (K : SurfaceCellComplex) (valid : K.OccurrencePairingValid) :
    K.PolygonalPreRealization → K.PolygonalRealization valid :=
  PolygonGluing.mk (K.polygonalIdentifications valid)
def spherePositiveOccurrence : sphere.BoundaryOccurrence :=
  ⟨false, ⟨0, by simp [sphere]⟩⟩
def sphereNegativeOccurrence : sphere.BoundaryOccurrence :=
  ⟨true, ⟨0, by simp [sphere]⟩⟩
@[simp]
theorem spherePositiveOccurrence_dart :
    sphere.occurrenceDart spherePositiveOccurrence = SignedDart.pos PUnit.unit := by
  simp [occurrenceDart, BoundaryOccurrence.dart, spherePositiveOccurrence, sphere]
@[simp]
theorem sphereNegativeOccurrence_dart :
    sphere.occurrenceDart sphereNegativeOccurrence = SignedDart.neg PUnit.unit := by
  simp [occurrenceDart, BoundaryOccurrence.dart, sphereNegativeOccurrence, sphere]
theorem sphere_occurrencePairingValid : sphere.OccurrencePairingValid := by
  refine ⟨sphere_isSurfaceValid, ?_⟩
  intro f
  cases f <;> simp [faceBoundaryLength, sphere]
theorem sphere_not_isBoundaryDart (d : sphere.Dart) : ¬sphere.IsBoundaryDart d := by
  rintro ⟨o, _ho, hunique⟩
  have hpositive : sphere.Occurs d spherePositiveOccurrence := by
    cases d <;> rename_i e <;> cases e
    · exact Or.inl spherePositiveOccurrence_dart
    · exact Or.inr spherePositiveOccurrence_dart
  have hnegative : sphere.Occurs d sphereNegativeOccurrence := by
    cases d <;> rename_i e <;> cases e
    · exact Or.inr sphereNegativeOccurrence_dart
    · exact Or.inl sphereNegativeOccurrence_dart
  have heq := (hunique spherePositiveOccurrence hpositive).trans
    (hunique sphereNegativeOccurrence hnegative).symm
  have hne : spherePositiveOccurrence ≠ sphereNegativeOccurrence := by
    intro h
    have hface := congrArg (fun o : sphere.BoundaryOccurrence ↦ o.1) h
    cases hface
  exact hne heq
def sphereBoundaryPairing : sphere.BoundaryPairing where
  source := spherePositiveOccurrence
  target := sphereNegativeOccurrence
  source_ne_target := by
    intro h; exact Bool.noConfusion (congrArg (fun o : sphere.BoundaryOccurrence => o.1) h)
  source_not_boundary := sphere_not_isBoundaryDart _
  target_not_boundary := sphere_not_isBoundaryDart _
  direction := .opposite
  compatible := by
    rfl
theorem sphereBoundaryPairing_mem :
    sphereBoundaryPairing.identification ∈
      sphere.polygonalIdentifications sphere_occurrencePairingValid :=
  pairing_identification_mem sphere_occurrencePairingValid sphereBoundaryPairing
end SurfaceCellComplex
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.LeanEval.ChallengeDeps -/
section
namespace Complex
abbrev ClosedUnitDisc : Type := Metric.closedBall (0 : ℂ) 1
end Complex
namespace LeanEval.Topology.ClassificationOfSurfaces
open Complex Set
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ClassificationOfSurfaces.Representatives -/
section
open scoped Manifold
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
abbrev SphereRepresentative : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
inductive NormalForm where
  | sphere
  | orientable (handles boundaryComponents : ℕ)
  | nonOrientable (crosscaps boundaryComponents : ℕ)
deriving DecidableEq, Repr
def NormalForm.IsEvalAdmissible : NormalForm → Prop
  | NormalForm.sphere => True
  | NormalForm.orientable handles boundaryComponents =>
      1 ≤ handles ∨ 1 ≤ boundaryComponents
  | NormalForm.nonOrientable crosscaps _boundaryComponents => 1 ≤ crosscaps
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.CanonicalWords -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace SurfaceCellComplex
theorem wordEdgeOccurrences_card_eq_count_edgeName
    {Edge : Type} [DecidableEq Edge]
    (word : List (SignedDart Edge)) (e : Edge) :
    (wordEdgeOccurrences word e).card =
      (word.map SignedDart.edgeName).count e := by
  let v : List.Vector (SignedDart Edge) word.length := ⟨word, rfl⟩
  convert (Fin.card_filter_univ_eq_vector_get_eq_count e (v.map SignedDart.edgeName)) using 1 <;> try rfl
  congr 1
  ext j
  simp [wordEdgeOccurrences, v, List.Vector.get, List.Vector.map] <;> rfl
end SurfaceCellComplex
namespace NormalForm
open SurfaceCellComplex
inductive OrientableEdge (p n : ℕ)
  | a : Fin p → OrientableEdge p n
  | b : Fin p → OrientableEdge p n
  | c : Fin n → OrientableEdge p n
  | h : Fin n → OrientableEdge p n
  deriving DecidableEq, Repr, Fintype
inductive NonOrientableEdge (p n : ℕ)
  | a : Fin p → NonOrientableEdge p n
  | c : Fin n → NonOrientableEdge p n
  | h : Fin n → NonOrientableEdge p n
  deriving DecidableEq, Repr, Fintype
def orientableHandleBlock {p n : ℕ} (i : Fin p) :
    List (SignedDart (OrientableEdge p n)) :=
  [.pos (.a i), .pos (.b i), .neg (.a i), .neg (.b i)]
def orientableBoundaryBlock {p n : ℕ} (i : Fin n) :
    List (SignedDart (OrientableEdge p n)) :=
  [.pos (.c i), .pos (.h i), .neg (.c i)]
def nonOrientableCrosscapBlock {p n : ℕ} (i : Fin p) :
    List (SignedDart (NonOrientableEdge p n)) :=
  [.pos (.a i), .pos (.a i)]
def nonOrientableBoundaryBlock {p n : ℕ} (i : Fin n) :
    List (SignedDart (NonOrientableEdge p n)) :=
  [.pos (.c i), .pos (.h i), .neg (.c i)]
def orientableBoundaryWord (p n : ℕ) : List (SignedDart (OrientableEdge p n)) :=
  (List.ofFn (fun i : Fin p ↦ orientableHandleBlock (n := n) i)).flatten ++
    (List.ofFn (fun i : Fin n ↦ orientableBoundaryBlock (p := p) i)).flatten
def nonOrientableBoundaryWord (p n : ℕ) :
    List (SignedDart (NonOrientableEdge p n)) :=
  (List.ofFn (fun i : Fin p ↦ nonOrientableCrosscapBlock (n := n) i)).flatten ++
    (List.ofFn (fun i : Fin n ↦ nonOrientableBoundaryBlock (p := p) i)).flatten
theorem orientableBoundaryWord_length (p n : ℕ) :
    (orientableBoundaryWord p n).length = 4 * p + 3 * n := by
  simp [orientableBoundaryWord, orientableHandleBlock, orientableBoundaryBlock, List.sum_ofFn,
    Nat.mul_comm]
theorem nonOrientableBoundaryWord_length (p n : ℕ) :
    (nonOrientableBoundaryWord p n).length = 2 * p + 3 * n := by
  simp [nonOrientableBoundaryWord, nonOrientableCrosscapBlock, nonOrientableBoundaryBlock,
    List.sum_ofFn, Nat.mul_comm]
theorem orientableBoundaryWord_edge_occurrences (p n : ℕ) (e : OrientableEdge p n) :
    (wordEdgeOccurrences (orientableBoundaryWord p n) e).card =
      match e with
      | .a _ => 2
      | .b _ => 2
      | .c _ => 2
      | .h _ => 1 := by
  rw [wordEdgeOccurrences_card_eq_count_edgeName]
  cases e <;>
    simp [orientableBoundaryWord, orientableHandleBlock, orientableBoundaryBlock,
      SignedDart.edgeName, List.count_flatten, List.sum_ofFn, List.count_cons,
      List.count_nil, beq_iff_eq, Finset.sum_add_distrib]
theorem nonOrientableBoundaryWord_edge_occurrences (p n : ℕ)
    (e : NonOrientableEdge p n) :
    (wordEdgeOccurrences (nonOrientableBoundaryWord p n) e).card =
      match e with
      | .a _ => 2
      | .c _ => 2
      | .h _ => 1 := by
  rw [wordEdgeOccurrences_card_eq_count_edgeName]
  cases e <;>
    simp [nonOrientableBoundaryWord, nonOrientableCrosscapBlock,
      nonOrientableBoundaryBlock, SignedDart.edgeName, List.count_flatten, List.sum_ofFn,
      List.count_cons, List.count_nil, beq_iff_eq, Finset.sum_add_distrib]
theorem orientableBoundaryWord_ne_nil {p n : ℕ} (h : 1 ≤ p ∨ 1 ≤ n) :
    orientableBoundaryWord p n ≠ [] := by
  intro hnil
  have hlength := orientableBoundaryWord_length p n
  rw [hnil] at hlength
  simp only [List.length_nil] at hlength
  omega
theorem nonOrientableBoundaryWord_ne_nil {p n : ℕ} (h : 1 ≤ p) :
    nonOrientableBoundaryWord p n ≠ [] := by
  intro hnil
  have hlength := nonOrientableBoundaryWord_length p n
  rw [hnil] at hlength
  simp only [List.length_nil] at hlength
  omega
end NormalForm
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.RepresentativeCarrier -/
section
namespace Complex
end Complex
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
open Complex
def quotEqvGenHomeomorph {X : Type*} [TopologicalSpace X] (r : X → X → Prop) :
    Quot r ≃ₜ Quotient (Relation.EqvGen.setoid r) where
  toFun :=
    Quot.lift
      (fun x ↦ @Quotient.mk' X (Relation.EqvGen.setoid r) x)
      fun _ _ h ↦ Quotient.sound (Relation.EqvGen.rel _ _ h)
  invFun :=
    Quotient.lift (Quot.mk r) fun _ _ h ↦ Quot.eqvGen_sound h
  left_inv := by
    intro q
    induction q using Quot.inductionOn
    rfl
  right_inv := by
    intro q
    induction q using Quotient.inductionOn
    rfl
  continuous_toFun :=
    continuous_quot_lift
      (fun _ _ h ↦ Quotient.sound (Relation.EqvGen.rel _ _ h))
      continuous_quotient_mk'
  continuous_invFun :=
    Continuous.quotient_lift continuous_quot_mk fun _ _ h ↦ Quot.eqvGen_sound h
namespace PolygonCell
noncomputable def closedUnitDiscHomeomorph (m : ℕ) :
    PolygonCell m ≃ₜ ClosedUnitDisc where
  toFun z := ⟨z.val, z.property⟩
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := PolygonCell.ext rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := PolygonCell.continuous_val.subtype_mk _
  continuous_invFun := continuous_induced_rng.2 continuous_subtype_val
end PolygonCell
namespace PolygonGluing
end PolygonGluing
namespace SurfaceCellComplex
end SurfaceCellComplex
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.SignedPresentation -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace SurfaceCellComplex
namespace SignedDart
def mapEquiv {α β : Type*} (e : α ≃ β) : SignedDart α ≃ SignedDart β where
  toFun
    | .pos a => .pos (e a)
    | .neg a => .neg (e a)
  invFun
    | .pos b => .pos (e.symm b)
    | .neg b => .neg (e.symm b)
  left_inv := by
    intro d
    cases d <;> simp
  right_inv := by
    intro d
    cases d <;> simp
end SignedDart
end SurfaceCellComplex
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.FiniteCyclicPresentation -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
open scoped BigOperators
structure FiniteCyclicPresentation where
  edgeCount : ℕ
  faces : List (List (SurfaceCellComplex.SignedDart (Fin edgeCount)))
namespace FiniteCyclicPresentation
open SurfaceCellComplex
abbrev Edge (P : FiniteCyclicPresentation) :=
  Fin P.edgeCount
abbrev Dart (P : FiniteCyclicPresentation) :=
  SignedDart P.Edge
abbrev Face (P : FiniteCyclicPresentation) :=
  Fin P.faces.length
def boundary (P : FiniteCyclicPresentation) (f : P.Face) : List P.Dart :=
  P.faces.get f
def edgeOfDart {α : Type*} : SignedDart α → α
  | .pos e => e
  | .neg e => e
namespace EdgeRelabeling
end EdgeRelabeling
@[simp]
theorem edgeOfDart_mapEquiv {α β : Type*} (e : α ≃ β) (d : SignedDart α) :
    edgeOfDart (SignedDart.mapEquiv e d) = e (edgeOfDart d) := by
  cases d <;> rfl
namespace OrientedFace
end OrientedFace
def faceEdgeMultiplicity (P : FiniteCyclicPresentation) (f : P.Face) (e : P.Edge) : ℕ :=
  ((P.boundary f).map edgeOfDart).count e
def edgeMultiplicity (P : FiniteCyclicPresentation) (e : P.Edge) : ℕ :=
  ∑ f : P.Face, P.faceEdgeMultiplicity f e
def IsBoundaryEdge (P : FiniteCyclicPresentation) (e : P.Edge) : Prop :=
  P.edgeMultiplicity e = 1
def IsSurfaceValid (P : FiniteCyclicPresentation) : Prop :=
  Nonempty P.Face ∧
    (∀ f, P.boundary f ≠ []) ∧
    (∀ f g, (P.boundary f).IsRotated (P.boundary g) → f = g) ∧
    ∀ e, P.edgeMultiplicity e = 1 ∨ P.edgeMultiplicity e = 2
abbrev twoMonogonSphere : FiniteCyclicPresentation where
  edgeCount := 1
  faces := [[.pos 0], [.neg 0]]
@[simp]
theorem twoMonogonSphere_boundary_zero :
    twoMonogonSphere.boundary 0 = [.pos 0] := by
  rfl
@[simp]
theorem twoMonogonSphere_boundary_one :
    twoMonogonSphere.boundary 1 = [.neg 0] := by
  rfl
theorem twoMonogonSphere_boundary_nonempty (f : twoMonogonSphere.Face) :
    twoMonogonSphere.boundary f ≠ [] := by
  fin_cases f <;> simp
theorem twoMonogonSphere_boundary_injective
    (f g : twoMonogonSphere.Face)
    (h : (twoMonogonSphere.boundary f).IsRotated
      (twoMonogonSphere.boundary g)) :
    f = g := by
  fin_cases f <;> fin_cases g
  · rfl
  · simp at h
  · simp at h
  · rfl
@[simp]
theorem twoMonogonSphere_edgeMultiplicity (e : twoMonogonSphere.Edge) :
    twoMonogonSphere.edgeMultiplicity e = 2 := by
  fin_cases e
  decide
theorem twoMonogonSphere_isSurfaceValid :
    twoMonogonSphere.IsSurfaceValid := by
  refine ⟨⟨0, by simp [twoMonogonSphere]⟩, twoMonogonSphere_boundary_nonempty,
    twoMonogonSphere_boundary_injective, ?_⟩
  intro e
  exact Or.inr (twoMonogonSphere_edgeMultiplicity e)
namespace PresentationIso
end PresentationIso
namespace SignedPresentationIso
end SignedPresentationIso
namespace SignedPresentationIso
end SignedPresentationIso
end FiniteCyclicPresentation
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.FiniteCyclicCanonical -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
open SurfaceCellComplex
namespace FiniteCyclicPresentation
theorem map_edgeOfDart_eq_map_edgeName {Edge : Type}
    (word : List (SignedDart Edge)) :
    word.map edgeOfDart = word.map SignedDart.edgeName := by
  induction word with
  | nil => rfl
  | cons d word ih =>
      cases d <;> simp [edgeOfDart, SignedDart.edgeName, ih]
noncomputable abbrev ofOneFaceWord {Edge : Type} [Fintype Edge]
    (word : List (SignedDart Edge)) : FiniteCyclicPresentation where
  edgeCount := Fintype.card Edge
  faces := [word.map (SignedDart.mapEquiv (Fintype.equivFin Edge))]
theorem ofOneFaceWord_boundary_zero {Edge : Type} [Fintype Edge]
    (word : List (SignedDart Edge)) :
    (ofOneFaceWord word).boundary 0 =
      word.map (SignedDart.mapEquiv (Fintype.equivFin Edge)) := by
  rfl
theorem ofOneFaceWord_face_eq_zero {Edge : Type} [Fintype Edge]
    (word : List (SignedDart Edge)) (f : (ofOneFaceWord word).Face) :
    f = 0 := by
  apply Fin.ext
  have hf := f.isLt
  change f.val <
    [word.map (SignedDart.mapEquiv (Fintype.equivFin Edge))].length at hf
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at hf
  change f.val = 0
  omega
theorem ofOneFaceWord_boundary {Edge : Type} [Fintype Edge]
    (word : List (SignedDart Edge)) (f : (ofOneFaceWord word).Face) :
    (ofOneFaceWord word).boundary f =
      word.map (SignedDart.mapEquiv (Fintype.equivFin Edge)) := by
  rw [ofOneFaceWord_face_eq_zero word f]
  exact ofOneFaceWord_boundary_zero word
noncomputable def ofOneFaceWordEdgeEquiv {Edge : Type} [Fintype Edge]
    (word : List (SignedDart Edge)) :
    Edge ≃ (ofOneFaceWord word).Edge := by
  change Edge ≃ Fin (Fintype.card Edge)
  exact Fintype.equivFin Edge
theorem ofOneFaceWord_edgeMultiplicity {Edge : Type} [Fintype Edge]
    [DecidableEq Edge] (word : List (SignedDart Edge)) (e : Edge) :
    (ofOneFaceWord word).edgeMultiplicity
        (ofOneFaceWordEdgeEquiv word e) =
      (word.map edgeOfDart).count e := by
  classical
  simp only [edgeMultiplicity, ofOneFaceWord, faceEdgeMultiplicity,
    ofOneFaceWordEdgeEquiv, id_eq, boundary, List.get_eq_getElem, List.length_cons,
    List.length_nil, Nat.reduceAdd, Fin.val_eq_zero, List.getElem_cons_zero,
    List.map_map, Function.comp_def, edgeOfDart_mapEquiv, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, zero_add, smul_eq_mul, one_mul]
  have hmap :
      word.map (fun x => Fintype.equivFin Edge (edgeOfDart x)) =
        (word.map edgeOfDart).map (Fintype.equivFin Edge) := by
    simp only [List.map_map, Function.comp_def]
  rw [hmap]
  exact List.count_map_of_injective (word.map edgeOfDart)
    (Fintype.equivFin Edge) (Fintype.equivFin Edge).injective e
theorem ofOneFaceWord_isSurfaceValid {Edge : Type} [Fintype Edge]
    [DecidableEq Edge] (word : List (SignedDart Edge))
    (hne : word ≠ [])
    (hmultiplicity :
      ∀ e : Edge,
        (word.map edgeOfDart).count e = 1 ∨
          (word.map edgeOfDart).count e = 2) :
    (ofOneFaceWord word).IsSurfaceValid := by
  classical
  refine ⟨⟨0, by simp [ofOneFaceWord]⟩, ?_, ?_, ?_⟩
  · intro f
    rw [ofOneFaceWord_boundary]
    intro hmapped
    apply hne
    have hlength := congrArg List.length hmapped
    simpa using hlength
  · intro f g _h
    rw [ofOneFaceWord_face_eq_zero word f,
      ofOneFaceWord_face_eq_zero word g]
  · intro a
    let e := (ofOneFaceWordEdgeEquiv word).symm a
    have ha : a = ofOneFaceWordEdgeEquiv word e := by
      exact ((ofOneFaceWordEdgeEquiv word).apply_symm_apply a).symm
    rw [ha, ofOneFaceWord_edgeMultiplicity]
    exact hmultiplicity e
end FiniteCyclicPresentation
namespace NormalForm
noncomputable def canonicalPresentation : NormalForm → FiniteCyclicPresentation
  | .sphere => FiniteCyclicPresentation.twoMonogonSphere
  | .orientable p n =>
      FiniteCyclicPresentation.ofOneFaceWord (orientableBoundaryWord p n)
  | .nonOrientable p n =>
      FiniteCyclicPresentation.ofOneFaceWord (nonOrientableBoundaryWord p n)
theorem canonicalPresentation_isSurfaceValid
    (N : NormalForm) (hN : N.IsEvalAdmissible) :
    N.canonicalPresentation.IsSurfaceValid := by
  cases N with
  | sphere =>
      exact FiniteCyclicPresentation.twoMonogonSphere_isSurfaceValid
  | orientable p n =>
      apply FiniteCyclicPresentation.ofOneFaceWord_isSurfaceValid
      · exact orientableBoundaryWord_ne_nil hN
      · intro e
        have hocc := orientableBoundaryWord_edge_occurrences p n e
        rw [SurfaceCellComplex.wordEdgeOccurrences_card_eq_count_edgeName] at hocc
        rw [FiniteCyclicPresentation.map_edgeOfDart_eq_map_edgeName]
        cases e <;> simp_all
  | nonOrientable p n =>
      apply FiniteCyclicPresentation.ofOneFaceWord_isSurfaceValid
      · exact nonOrientableBoundaryWord_ne_nil hN
      · intro e
        have hocc := nonOrientableBoundaryWord_edge_occurrences p n e
        rw [SurfaceCellComplex.wordEdgeOccurrences_card_eq_count_edgeName] at hocc
        rw [FiniteCyclicPresentation.map_edgeOfDart_eq_map_edgeName]
        cases e <;> simp_all
end NormalForm
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ClassificationOfSurfaces.FiniteCyclicRealization -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace FiniteCyclicPresentation
open scoped BigOperators
open SurfaceCellComplex
abbrev BoundaryOccurrence (P : FiniteCyclicPresentation) :=
  Σ f : P.Face, Fin (P.boundary f).length
instance boundaryOccurrenceFintype (P : FiniteCyclicPresentation) :
    Fintype P.BoundaryOccurrence :=
  inferInstance
namespace BoundaryOccurrence
def dart {P : FiniteCyclicPresentation} (o : P.BoundaryOccurrence) : P.Dart :=
  (P.boundary o.1).get o.2
def edge {P : FiniteCyclicPresentation} (o : P.BoundaryOccurrence) : P.Edge :=
  edgeOfDart o.dart
end BoundaryOccurrence
def occurrenceSide (P : FiniteCyclicPresentation) (o : P.BoundaryOccurrence) :
    PolygonGluing.Side P.Face fun f => (P.boundary f).length :=
  ⟨o.1, o.2⟩
noncomputable def edgeOccurrences (P : FiniteCyclicPresentation) (e : P.Edge) :
    Finset P.BoundaryOccurrence := by
  classical
  exact Finset.univ.filter fun o => o.edge = e
@[simp]
theorem mem_edgeOccurrences (P : FiniteCyclicPresentation) (e : P.Edge)
    (o : P.BoundaryOccurrence) :
    o ∈ P.edgeOccurrences e ↔ o.edge = e := by
  classical
  simp [edgeOccurrences]
private noncomputable def boundaryIndexCount
    (P : FiniteCyclicPresentation) (f : P.Face) (e : P.Edge) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin (P.boundary f).length)).filter
    fun i => edgeOfDart ((P.boundary f).get i) = e).card
private theorem boundaryIndexCount_eq_faceEdgeMultiplicity
    (P : FiniteCyclicPresentation) (f : P.Face) (e : P.Edge) :
    P.boundaryIndexCount f e = P.faceEdgeMultiplicity f e := by
  classical
  unfold boundaryIndexCount faceEdgeMultiplicity
  let v : List.Vector P.Edge (P.boundary f).length :=
    List.Vector.ofFn fun i => edgeOfDart ((P.boundary f).get i)
  simpa [v, List.ofFn_comp'] using
    Fin.card_filter_univ_eq_vector_get_eq_count e v
theorem edgeMultiplicity_eq_card_edgeOccurrences
    (P : FiniteCyclicPresentation) (e : P.Edge) :
    P.edgeMultiplicity e = (P.edgeOccurrences e).card := by
  classical
  let allOccurrences : Finset P.BoundaryOccurrence :=
    (Finset.univ : Finset P.Face).sigma fun f =>
      (Finset.univ : Finset (Fin (P.boundary f).length))
  have hall : allOccurrences = Finset.univ := by
    ext o
    simp [allOccurrences]
  calc
    P.edgeMultiplicity e =
        ∑ f : P.Face, P.boundaryIndexCount f e := by
      unfold edgeMultiplicity
      apply Finset.sum_congr rfl
      intro f _hf
      exact (P.boundaryIndexCount_eq_faceEdgeMultiplicity f e).symm
    _ = (allOccurrences.filter fun o => o.edge = e).card := by
      unfold boundaryIndexCount
      rw [show allOccurrences =
          (Finset.univ : Finset P.Face).sigma fun f =>
            (Finset.univ : Finset (Fin (P.boundary f).length)) by
        rfl]
      rw [← Finset.card_sigma]
      congr 1
      ext o
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] <;> rfl
    _ = (P.edgeOccurrences e).card := by
      rw [hall]
      rfl
structure BoundaryPairing (P : FiniteCyclicPresentation) where
  source : P.BoundaryOccurrence
  target : P.BoundaryOccurrence
  source_ne_target : source ≠ target
  source_not_boundary : ¬P.IsBoundaryEdge source.edge
  target_not_boundary : ¬P.IsBoundaryEdge target.edge
  direction : PolygonGluing.ParameterDirection
  compatible :
    match direction with
    | .same => target.dart = source.dart
    | .opposite => target.dart = source.dart.flip
namespace IsSurfaceValid
end IsSurfaceValid
namespace BoundaryPairing
def identification {P : FiniteCyclicPresentation} (pairing : P.BoundaryPairing) :
    PolygonGluing.Identification P.Face fun f => (P.boundary f).length where
  source := P.occurrenceSide pairing.source
  target := P.occurrenceSide pairing.target
  direction := pairing.direction
end BoundaryPairing
def polygonalIdentifications
    (P : FiniteCyclicPresentation) (_valid : P.IsSurfaceValid) :
    Set (PolygonGluing.Identification P.Face fun f => (P.boundary f).length) :=
  Set.range BoundaryPairing.identification
@[simp]
theorem pairing_identification_mem
    {P : FiniteCyclicPresentation} (valid : P.IsSurfaceValid)
    (pairing : P.BoundaryPairing) :
    pairing.identification ∈ P.polygonalIdentifications valid :=
  ⟨pairing, rfl⟩
abbrev PolygonalPreRealization (P : FiniteCyclicPresentation) : Type :=
  PolygonGluing.PreRealization P.Face fun f => (P.boundary f).length
abbrev PolygonalGluingRel
    (P : FiniteCyclicPresentation) (valid : P.IsSurfaceValid) :
    Setoid P.PolygonalPreRealization :=
  PolygonGluing.setoid (P.polygonalIdentifications valid)
abbrev PolygonalRealization
    (P : FiniteCyclicPresentation) (valid : P.IsSurfaceValid) : Type :=
  PolygonGluing.Realization (P.polygonalIdentifications valid)
namespace RealizationEquivData
end RealizationEquivData
end FiniteCyclicPresentation
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.SphereCarrierGeometry -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
open Complex
open scoped ComplexConjugate
namespace PolygonCell
noncomputable def conjHomeomorph (n : ℕ) : PolygonCell n ≃ₜ PolygonCell n where
  toFun z := ⟨conj z.val, by
    simpa only [Metric.mem_closedBall, Complex.dist_eq, sub_zero, Complex.norm_conj]
      using z.property⟩
  invFun z := ⟨conj z.val, by
    simpa only [Metric.mem_closedBall, Complex.dist_eq, sub_zero, Complex.norm_conj]
      using z.property⟩
  left_inv z := by
    apply PolygonCell.ext
    exact Complex.conj_conj z.val
  right_inv z := by
    apply PolygonCell.ext
    exact Complex.conj_conj z.val
  continuous_toFun :=
    continuous_induced_rng.2 (Complex.continuous_conj.comp PolygonCell.continuous_val)
  continuous_invFun :=
    continuous_induced_rng.2 (Complex.continuous_conj.comp PolygonCell.continuous_val)
@[simp]
theorem conjHomeomorph_apply (n : ℕ) (z : PolygonCell n) :
    (conjHomeomorph n z).val = conj z.val :=
  rfl
theorem conj_side_symm_monogon (t : unitInterval) :
    conj ((side (0 : Fin 1) (unitInterval.symm t) : PolygonCell 1).val) =
      (side (0 : Fin 1) t : PolygonCell 1).val := by
  change conj (Circle.exp (sideAngle (0 : Fin 1) (unitInterval.symm t)) : ℂ) =
    (Circle.exp (sideAngle (0 : Fin 1) t) : ℂ)
  rw [← Circle.coe_inv_eq_conj, ← Circle.exp_neg]
  apply congrArg (fun z : Circle ↦ (z : ℂ))
  apply Circle.exp_eq_exp.mpr
  refine ⟨-1, ?_⟩
  simp only [sideAngle, Fin.val_zero, Nat.cast_one, div_one, Int.cast_neg, Int.cast_one,
    neg_mul, one_mul, unitInterval.coe_symm_eq]
  ring
noncomputable instance (n : ℕ) : CompactSpace (PolygonCell n) :=
  (closedUnitDiscHomeomorph n).symm.compactSpace
end PolygonCell
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.SphereHemisphere -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
open Complex
open scoped ComplexConjugate
namespace PolygonCell
theorem normSq_le_one {n : ℕ} (z : PolygonCell n) : Complex.normSq z.val ≤ 1 := by
  rw [Complex.normSq_eq_norm_sq, sq_le_one_iff_abs_le_one, abs_norm]
  simpa only [Metric.mem_closedBall, Complex.dist_eq, sub_zero] using z.property
noncomputable def hemisphereHeight {n : ℕ} (z : PolygonCell n) : ℝ :=
  Real.sqrt (1 - Complex.normSq z.val)
theorem hemisphereHeight_nonneg {n : ℕ} (z : PolygonCell n) :
    0 ≤ hemisphereHeight z :=
  Real.sqrt_nonneg _
@[simp]
theorem hemisphereHeight_sq {n : ℕ} (z : PolygonCell n) :
    hemisphereHeight z ^ 2 = 1 - Complex.normSq z.val := by
  exact Real.sq_sqrt (sub_nonneg.mpr (normSq_le_one z))
theorem continuous_hemisphereHeight {n : ℕ} :
    Continuous (hemisphereHeight : PolygonCell n → ℝ) := by
  unfold hemisphereHeight
  exact Real.continuous_sqrt.comp
    (continuous_const.sub (Complex.continuous_normSq.comp PolygonCell.continuous_val))
noncomputable def upperHemisphereVector (z : PolygonCell 1) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[z.val.re, z.val.im, hemisphereHeight z]
noncomputable def lowerHemisphereVector (z : PolygonCell 1) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(conj z.val).re, (conj z.val).im, -hemisphereHeight z]
theorem upperHemisphereVector_norm (z : PolygonCell 1) :
    ‖upperHemisphereVector z‖ = 1 := by
  have hsquare : ‖upperHemisphereVector z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [upperHemisphereVector, Fin.sum_univ_succ, Complex.normSq_apply]
    ring
  nlinarith [norm_nonneg (upperHemisphereVector z)]
theorem lowerHemisphereVector_norm (z : PolygonCell 1) :
    ‖lowerHemisphereVector z‖ = 1 := by
  have hsquare : ‖lowerHemisphereVector z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [lowerHemisphereVector, Fin.sum_univ_succ, Complex.normSq_apply]
    ring
  nlinarith [norm_nonneg (lowerHemisphereVector z)]
theorem continuous_upperHemisphereVector : Continuous upperHemisphereVector := by
  unfold upperHemisphereVector
  have h₁ : Continuous (fun z : PolygonCell 1 => z.val) := PolygonCell.continuous_val
  have h₂ : Continuous (fun z : PolygonCell 1 => z.hemisphereHeight) := continuous_hemisphereHeight
  fun_prop
theorem continuous_lowerHemisphereVector : Continuous lowerHemisphereVector := by
  unfold lowerHemisphereVector
  have h₁ : Continuous (fun z : PolygonCell 1 => z.val) := PolygonCell.continuous_val
  have h₂ : Continuous (fun z : PolygonCell 1 => z.hemisphereHeight) := continuous_hemisphereHeight
  fun_prop
noncomputable def upperHemisphere : C(PolygonCell 1, SphereRepresentative) where
  toFun z := ⟨upperHemisphereVector z, by
    rw [Metric.mem_sphere]
    simpa only [dist_eq_norm, sub_zero] using upperHemisphereVector_norm z⟩
  continuous_toFun := continuous_upperHemisphereVector.subtype_mk fun z ↦ by
    rw [Metric.mem_sphere]
    simpa only [dist_eq_norm, sub_zero] using upperHemisphereVector_norm z
noncomputable def lowerHemisphere : C(PolygonCell 1, SphereRepresentative) where
  toFun z := ⟨lowerHemisphereVector z, by
    rw [Metric.mem_sphere]
    simpa only [dist_eq_norm, sub_zero] using lowerHemisphereVector_norm z⟩
  continuous_toFun := continuous_lowerHemisphereVector.subtype_mk fun z ↦ by
    rw [Metric.mem_sphere]
    simpa only [dist_eq_norm, sub_zero] using lowerHemisphereVector_norm z
@[simp]
theorem hemisphereHeight_side_monogon (t : unitInterval) :
    hemisphereHeight (side (0 : Fin 1) t) = 0 := by
  unfold hemisphereHeight
  have hnorm : ‖((side (0 : Fin 1) t : PolygonCell 1).val : ℂ)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (side_mem_sphere (0 : Fin 1) t)
  rw [Complex.normSq_eq_norm_sq, hnorm]
  norm_num
theorem upperHemisphere_side_eq_lowerHemisphere_side_symm (t : unitInterval) :
    upperHemisphere (side (0 : Fin 1) t) =
      lowerHemisphere (side (0 : Fin 1) (unitInterval.symm t)) := by
  apply Subtype.ext
  change upperHemisphereVector (side (0 : Fin 1) t) =
    lowerHemisphereVector (side (0 : Fin 1) (unitInterval.symm t))
  unfold upperHemisphereVector lowerHemisphereVector
  rw [conj_side_symm_monogon]
  ext i
  fin_cases i <;> simp
theorem lowerHemisphere_side_eq_upperHemisphere_side_symm (t : unitInterval) :
    lowerHemisphere (side (0 : Fin 1) t) =
      upperHemisphere (side (0 : Fin 1) (unitInterval.symm t)) := by
  simpa only [unitInterval.symm_symm] using
    (upperHemisphere_side_eq_lowerHemisphere_side_symm (unitInterval.symm t)).symm
end PolygonCell
namespace SurfaceCellComplex
theorem sphereBoundaryOccurrence_eq (occurrence : sphere.BoundaryOccurrence) :
    occurrence = spherePositiveOccurrence ∨ occurrence = sphereNegativeOccurrence := by
  rcases occurrence with ⟨face, index⟩
  cases face
  · change Fin 1 at index
    have hindex : index = 0 := Fin.eq_zero index
    subst index
    exact Or.inl rfl
  · change Fin 1 at index
    have hindex : index = 0 := Fin.eq_zero index
    subst index
    exact Or.inr rfl
theorem mem_sphere_polygonalIdentifications_iff
    (identification :
      PolygonGluing.Identification sphere.Face sphere.faceBoundaryLength) :
    identification ∈ sphere.polygonalIdentifications sphere_occurrencePairingValid ↔
      identification = sphereBoundaryPairing.identification ∨
        identification = swapIdentification sphereBoundaryPairing.identification := by
  change identification ∈ Set.range BoundaryPairing.identification ↔ _
  constructor
  · rintro
      ⟨⟨source, target, hne, _hsource, _htarget, direction, hcompatible⟩, rfl⟩
    rcases sphereBoundaryOccurrence_eq source with rfl | rfl
    · rcases sphereBoundaryOccurrence_eq target with rfl | rfl
      · exact (hne rfl).elim
      · cases direction with
        | same => simp at hcompatible
        | opposite => exact Or.inl rfl
    · rcases sphereBoundaryOccurrence_eq target with rfl | rfl
      · cases direction with
        | same => simp at hcompatible
        | opposite => exact Or.inr rfl
      · exact (hne rfl).elim
  · rintro (rfl | rfl)
    · exact sphereBoundaryPairing_mem
    · exact swapIdentification_mem_polygonalIdentifications
        sphere_occurrencePairingValid sphereBoundaryPairing_mem
noncomputable def spherePreMap : C(sphere.PolygonalPreRealization, SphereRepresentative) where
  toFun
    | ⟨false, z⟩ => PolygonCell.upperHemisphere z
    | ⟨true, z⟩ => PolygonCell.lowerHemisphere z
  continuous_toFun := by
    apply continuous_sigma
    intro face
    cases face
    · exact PolygonCell.upperHemisphere.continuous
    · exact PolygonCell.lowerHemisphere.continuous
@[simp]
theorem spherePreMap_false (z : PolygonCell 1) :
    spherePreMap ⟨false, z⟩ = PolygonCell.upperHemisphere z :=
  rfl
@[simp]
theorem spherePreMap_true (z : PolygonCell 1) :
    spherePreMap ⟨true, z⟩ = PolygonCell.lowerHemisphere z :=
  rfl
theorem spherePreMap_sphereBoundaryPairing (t : unitInterval) :
    spherePreMap (sphereBoundaryPairing.identification.source.point t) =
      spherePreMap
        (sphereBoundaryPairing.identification.target.point
          (sphereBoundaryPairing.identification.parameter t)) := by
  change PolygonCell.upperHemisphere (PolygonCell.side (0 : Fin 1) t) =
    PolygonCell.lowerHemisphere
      (PolygonCell.side (0 : Fin 1) (unitInterval.symm t))
  exact PolygonCell.upperHemisphere_side_eq_lowerHemisphere_side_symm t
theorem spherePreMap_swapSphereBoundaryPairing (t : unitInterval) :
    spherePreMap
        ((swapIdentification sphereBoundaryPairing.identification).source.point t) =
      spherePreMap
        ((swapIdentification sphereBoundaryPairing.identification).target.point
          ((swapIdentification sphereBoundaryPairing.identification).parameter t)) := by
  change PolygonCell.lowerHemisphere (PolygonCell.side (0 : Fin 1) t) =
    PolygonCell.upperHemisphere
      (PolygonCell.side (0 : Fin 1) (unitInterval.symm t))
  exact PolygonCell.lowerHemisphere_side_eq_upperHemisphere_side_symm t
theorem spherePreMap_eq_of_generator
    {x y : sphere.PolygonalPreRealization}
    (hxy :
      PolygonGluing.Generator
        (sphere.polygonalIdentifications sphere_occurrencePairingValid) x y) :
    spherePreMap x = spherePreMap y := by
  cases hxy with
  | glue identification hidentification t =>
      rw [mem_sphere_polygonalIdentifications_iff] at hidentification
      rcases hidentification with rfl | rfl
      · exact spherePreMap_sphereBoundaryPairing t
      · exact spherePreMap_swapSphereBoundaryPairing t
end SurfaceCellComplex
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.SphereQuotientHomeomorph -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
open Complex
open scoped ComplexConjugate
namespace PolygonCell
theorem upperHemisphere_injective : Function.Injective upperHemisphere := by
  intro z w hzw
  apply PolygonCell.ext
  apply Complex.ext
  · simpa [upperHemisphere, upperHemisphereVector] using
      congrArg (fun x : SphereRepresentative ↦ x.val 0) hzw
  · simpa [upperHemisphere, upperHemisphereVector] using
      congrArg (fun x : SphereRepresentative ↦ x.val 1) hzw
theorem lowerHemisphere_injective : Function.Injective lowerHemisphere := by
  intro z w hzw
  apply PolygonCell.ext
  have hconj : conj z.val = conj w.val := by
    apply Complex.ext
    · simpa [lowerHemisphere, lowerHemisphereVector] using
        congrArg (fun x : SphereRepresentative ↦ x.val 0) hzw
    · simpa [lowerHemisphere, lowerHemisphereVector] using
        congrArg (fun x : SphereRepresentative ↦ x.val 1) hzw
  simpa using congrArg conj hconj
theorem mem_sphere_of_hemisphereHeight_eq_zero {n : ℕ} (z : PolygonCell n)
    (hz : hemisphereHeight z = 0) :
    z.val ∈ Metric.sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsquare := hemisphereHeight_sq z
  norm_num [hz, Complex.normSq_eq_norm_sq] at hsquare
  nlinarith [norm_nonneg z.val]
noncomputable def sphereDiskPoint (x : SphereRepresentative) : PolygonCell 1 :=
  ⟨Complex.mk (x.val 0) (x.val 1), by
    rw [Metric.mem_closedBall, Complex.dist_eq, sub_zero]
    have hnorm := mem_sphere_zero_iff_norm.mp x.property
    have hsquare := congrArg (fun r : ℝ ↦ r ^ 2) hnorm
    rw [EuclideanSpace.real_norm_sq_eq] at hsquare
    have hsum : x.val 0 ^ 2 + x.val 1 ^ 2 + x.val 2 ^ 2 = 1 := by
      simp [Fin.sum_univ_succ] at hsquare
      nlinarith
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num)]
    rw [Complex.sq_norm, Complex.normSq_mk]
    nlinarith [sq_nonneg (x.val 2)]⟩
@[simp]
theorem sphereDiskPoint_re (x : SphereRepresentative) :
    (sphereDiskPoint x).val.re = x.val 0 :=
  rfl
@[simp]
theorem sphereDiskPoint_im (x : SphereRepresentative) :
    (sphereDiskPoint x).val.im = x.val 1 :=
  rfl
@[simp]
theorem hemisphereHeight_sphereDiskPoint (x : SphereRepresentative) :
    hemisphereHeight (sphereDiskPoint x) = |x.val 2| := by
  unfold hemisphereHeight
  have hnorm := mem_sphere_zero_iff_norm.mp x.property
  have hsquare := congrArg (fun r : ℝ ↦ r ^ 2) hnorm
  rw [EuclideanSpace.real_norm_sq_eq] at hsquare
  have hsum : x.val 0 ^ 2 + x.val 1 ^ 2 + x.val 2 ^ 2 = 1 := by
    simp [Fin.sum_univ_succ] at hsquare
    nlinarith
  rw [show 1 - Complex.normSq (sphereDiskPoint x).val = x.val 2 ^ 2 by
    rw [Complex.normSq_apply]
    simp only [sphereDiskPoint_re, sphereDiskPoint_im]
    nlinarith]
  exact Real.sqrt_sq_eq_abs _
@[simp]
theorem hemisphereHeight_conjHomeomorph {n : ℕ} (z : PolygonCell n) :
    hemisphereHeight (conjHomeomorph n z) = hemisphereHeight z := by
  simp [hemisphereHeight, Complex.normSq_conj]
theorem upperHemisphere_sphereDiskPoint (x : SphereRepresentative) (hx : 0 ≤ x.val 2) :
    upperHemisphere (sphereDiskPoint x) = x := by
  apply Subtype.ext
  ext i
  fin_cases i <;>
    simp [upperHemisphere, upperHemisphereVector, abs_of_nonneg hx]
theorem lowerHemisphere_conj_sphereDiskPoint (x : SphereRepresentative) (hx : x.val 2 ≤ 0) :
    lowerHemisphere (conjHomeomorph 1 (sphereDiskPoint x)) = x := by
  apply Subtype.ext
  ext i
  fin_cases i <;>
    simp [lowerHemisphere, lowerHemisphereVector, abs_of_nonpos hx]
end PolygonCell
namespace SurfaceCellComplex
theorem spherePreMap_eq_of_gluingRel
    {x y : sphere.PolygonalPreRealization}
    (hxy : sphere.PolygonalGluingRel sphere_occurrencePairingValid x y) :
    spherePreMap x = spherePreMap y := by
  change Relation.EqvGen
    (PolygonGluing.Generator
      (sphere.polygonalIdentifications sphere_occurrencePairingValid)) x y at hxy
  induction hxy with
  | rel _ _ h => exact spherePreMap_eq_of_generator h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ hxy hyz => exact hxy.trans hyz
noncomputable def sphereQuotientMap :
    C(sphere.PolygonalRealization sphere_occurrencePairingValid, SphereRepresentative) where
  toFun := Quotient.lift spherePreMap fun _ _ hxy ↦ spherePreMap_eq_of_gluingRel hxy
  continuous_toFun :=
    spherePreMap.continuous.quotient_lift fun _ _ hxy ↦ spherePreMap_eq_of_gluingRel hxy
theorem sphereGluingRel_of_upperHemisphere_eq_lowerHemisphere
    (z w : PolygonCell 1)
    (hzw : PolygonCell.upperHemisphere z = PolygonCell.lowerHemisphere w) :
    sphere.PolygonalGluingRel sphere_occurrencePairingValid
      ⟨false, z⟩ ⟨true, w⟩ := by
  have hheight :
      PolygonCell.hemisphereHeight z = -PolygonCell.hemisphereHeight w := by
    simpa [PolygonCell.upperHemisphere, PolygonCell.lowerHemisphere,
      PolygonCell.upperHemisphereVector, PolygonCell.lowerHemisphereVector] using
      congrArg (fun x : SphereRepresentative ↦ x.val 2) hzw
  have hzheight : PolygonCell.hemisphereHeight z = 0 := by
    nlinarith [PolygonCell.hemisphereHeight_nonneg z,
      PolygonCell.hemisphereHeight_nonneg w]
  obtain ⟨i, t, hit⟩ :=
    PolygonCell.exists_side_eq_of_mem_sphere (n := 1) (by decide) z
      (PolygonCell.mem_sphere_of_hemisphereHeight_eq_zero z hzheight)
  have hi : i = 0 := Fin.eq_zero i
  subst i
  have hcomplex :
      (PolygonCell.side (0 : Fin 1) t : PolygonCell 1).val = conj w.val := by
    rw [hit]
    apply Complex.ext
    · simpa [PolygonCell.upperHemisphere, PolygonCell.lowerHemisphere,
        PolygonCell.upperHemisphereVector, PolygonCell.lowerHemisphereVector] using
        congrArg (fun x : SphereRepresentative ↦ x.val 0) hzw
    · simpa [PolygonCell.upperHemisphere, PolygonCell.lowerHemisphere,
        PolygonCell.upperHemisphereVector, PolygonCell.lowerHemisphereVector] using
        congrArg (fun x : SphereRepresentative ↦ x.val 1) hzw
  have hw :
      w = PolygonCell.side (0 : Fin 1) (unitInterval.symm t) := by
    apply PolygonCell.ext
    have hconj := congrArg conj hcomplex
    rw [Complex.conj_conj] at hconj
    have hside :
        conj ((PolygonCell.side (0 : Fin 1) t : PolygonCell 1).val) =
          (PolygonCell.side (0 : Fin 1) (unitInterval.symm t) : PolygonCell 1).val := by
      simpa only [unitInterval.symm_symm] using
        PolygonCell.conj_side_symm_monogon (unitInterval.symm t)
    exact hconj.symm.trans hside
  rw [← hit, hw]
  exact PolygonGluing.related_of_mem sphereBoundaryPairing.identification
    sphereBoundaryPairing_mem t
theorem sphereGluingRel_of_spherePreMap_eq
    {x y : sphere.PolygonalPreRealization}
    (hxy : spherePreMap x = spherePreMap y) :
    sphere.PolygonalGluingRel sphere_occurrencePairingValid x y := by
  rcases x with ⟨face, z⟩
  rcases y with ⟨face', w⟩
  cases face <;> cases face'
  · have hzw : z = w := PolygonCell.upperHemisphere_injective hxy
    subst w
    exact Relation.EqvGen.refl _
  · exact sphereGluingRel_of_upperHemisphere_eq_lowerHemisphere z w hxy
  · exact Relation.EqvGen.symm _ _
      (sphereGluingRel_of_upperHemisphere_eq_lowerHemisphere w z hxy.symm)
  · have hzw : z = w := PolygonCell.lowerHemisphere_injective hxy
    subst w
    exact Relation.EqvGen.refl _
theorem sphereQuotientMap_injective : Function.Injective sphereQuotientMap := by
  intro q r hqr
  induction q using Quotient.inductionOn with
  | _ x =>
      induction r using Quotient.inductionOn with
      | _ y =>
          apply Quotient.sound
          apply sphereGluingRel_of_spherePreMap_eq
          change spherePreMap x = spherePreMap y at hqr
          exact hqr
theorem sphereQuotientMap_surjective : Function.Surjective sphereQuotientMap := by
  intro x
  by_cases hx : 0 ≤ x.val 2
  · refine ⟨sphere.polygonalMk sphere_occurrencePairingValid
        ⟨false, PolygonCell.sphereDiskPoint x⟩, ?_⟩
    change PolygonCell.upperHemisphere (PolygonCell.sphereDiskPoint x) = x
    exact PolygonCell.upperHemisphere_sphereDiskPoint x hx
  · have hx' : x.val 2 ≤ 0 := le_of_not_ge hx
    refine ⟨sphere.polygonalMk sphere_occurrencePairingValid
        ⟨true, PolygonCell.conjHomeomorph 1 (PolygonCell.sphereDiskPoint x)⟩, ?_⟩
    change
      PolygonCell.lowerHemisphere
        (PolygonCell.conjHomeomorph 1 (PolygonCell.sphereDiskPoint x)) = x
    exact PolygonCell.lowerHemisphere_conj_sphereDiskPoint x hx'
theorem sphereQuotientMap_bijective : Function.Bijective sphereQuotientMap :=
  ⟨sphereQuotientMap_injective, sphereQuotientMap_surjective⟩
noncomputable def spherePolygonalRealizationEquiv :
    sphere.PolygonalRealization sphere_occurrencePairingValid ≃ SphereRepresentative :=
  Equiv.ofBijective sphereQuotientMap sphereQuotientMap_bijective
noncomputable def spherePolygonalRealizationHomeomorph :
    sphere.PolygonalRealization sphere_occurrencePairingValid ≃ₜ SphereRepresentative :=
  Continuous.homeoOfEquivCompactToT2
    (f := spherePolygonalRealizationEquiv) sphereQuotientMap.continuous
end SurfaceCellComplex
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.FiniteCyclicSphereRealization -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
namespace FiniteCyclicPresentation
def twoMonogonFaceEquiv : twoMonogonSphere.Face ≃ Bool where
  toFun f := if f = 0 then false else true
  invFun b := if b then 1 else 0
  left_inv := by
    intro f
    fin_cases f <;> simp
  right_inv := by
    intro b
    cases b <;> simp
noncomputable def twoMonogonFaceHomeomorph (f : twoMonogonSphere.Face) :
    PolygonCell (twoMonogonSphere.boundary f).length ≃ₜ
      PolygonCell (SurfaceCellComplex.sphere.faceBoundaryLength
        (twoMonogonFaceEquiv f)) where
  toFun z := ⟨z.val, z.property⟩
  invFun z := ⟨z.val, z.property⟩
  left_inv := fun _ => PolygonCell.ext rfl
  right_inv := fun _ => PolygonCell.ext rfl
  continuous_toFun :=
    continuous_induced_rng.2 PolygonCell.continuous_val
  continuous_invFun :=
    continuous_induced_rng.2 PolygonCell.continuous_val
noncomputable def twoMonogonPreHomeomorph :
    twoMonogonSphere.PolygonalPreRealization ≃ₜ
      SurfaceCellComplex.sphere.PolygonalPreRealization :=
  (IsHomeomorph.sigmaMap twoMonogonFaceEquiv.bijective
      (fun f => (twoMonogonFaceHomeomorph f).isHomeomorph)).homeomorph
    (Sigma.map twoMonogonFaceEquiv fun f => twoMonogonFaceHomeomorph f)
@[simp]
theorem twoMonogonPreHomeomorph_zero (z : PolygonCell 1) :
    twoMonogonPreHomeomorph ⟨(0 : twoMonogonSphere.Face), z⟩ =
      ⟨false, z⟩ := by
  apply Sigma.ext
  · rfl
  · exact HEq.rfl
@[simp]
theorem twoMonogonPreHomeomorph_one (z : PolygonCell 1) :
    twoMonogonPreHomeomorph ⟨(1 : twoMonogonSphere.Face), z⟩ =
      ⟨true, z⟩ := by
  apply Sigma.ext
  · rfl
  · exact HEq.rfl
def twoMonogonPositiveOccurrence : twoMonogonSphere.BoundaryOccurrence :=
  ⟨0, ⟨0, by simp [twoMonogonSphere, boundary]⟩⟩
def twoMonogonNegativeOccurrence : twoMonogonSphere.BoundaryOccurrence :=
  ⟨1, ⟨0, by simp [twoMonogonSphere, boundary]⟩⟩
@[simp]
theorem twoMonogonPositiveOccurrence_dart :
    twoMonogonPositiveOccurrence.dart = .pos 0 :=
  by simp [twoMonogonPositiveOccurrence, BoundaryOccurrence.dart,
    twoMonogonSphere, boundary]
@[simp]
theorem twoMonogonNegativeOccurrence_dart :
    twoMonogonNegativeOccurrence.dart = .neg 0 :=
  by simp [twoMonogonNegativeOccurrence, BoundaryOccurrence.dart,
    twoMonogonSphere, boundary]
theorem twoMonogonBoundaryOccurrence_eq
    (occurrence : twoMonogonSphere.BoundaryOccurrence) :
    occurrence = twoMonogonPositiveOccurrence ∨
      occurrence = twoMonogonNegativeOccurrence := by
  rcases occurrence with ⟨face, index⟩
  fin_cases face
  · change Fin 1 at index
    have hindex : index = 0 := Fin.eq_zero index
    subst index
    left
    apply Sigma.ext
    · rfl
    · exact HEq.rfl
  · change Fin 1 at index
    have hindex : index = 0 := Fin.eq_zero index
    subst index
    right
    apply Sigma.ext
    · rfl
    · exact HEq.rfl
theorem twoMonogon_not_isBoundaryEdge (e : twoMonogonSphere.Edge) :
    ¬twoMonogonSphere.IsBoundaryEdge e := by
  intro h
  rw [IsBoundaryEdge, twoMonogonSphere_edgeMultiplicity] at h
  omega
def twoMonogonBoundaryPairing : twoMonogonSphere.BoundaryPairing where
  source := twoMonogonPositiveOccurrence
  target := twoMonogonNegativeOccurrence
  source_ne_target := by
    simp [twoMonogonPositiveOccurrence, twoMonogonNegativeOccurrence]
  source_not_boundary := twoMonogon_not_isBoundaryEdge _
  target_not_boundary := twoMonogon_not_isBoundaryEdge _
  direction := .opposite
  compatible := by simp [SurfaceCellComplex.SignedDart.flip]
def twoMonogonReverseBoundaryPairing : twoMonogonSphere.BoundaryPairing where
  source := twoMonogonNegativeOccurrence
  target := twoMonogonPositiveOccurrence
  source_ne_target := by
    simp [twoMonogonPositiveOccurrence, twoMonogonNegativeOccurrence]
  source_not_boundary := twoMonogon_not_isBoundaryEdge _
  target_not_boundary := twoMonogon_not_isBoundaryEdge _
  direction := .opposite
  compatible := by simp [SurfaceCellComplex.SignedDart.flip]
theorem twoMonogonBoundaryPairing_mem :
    twoMonogonBoundaryPairing.identification ∈
      twoMonogonSphere.polygonalIdentifications
        twoMonogonSphere_isSurfaceValid :=
  pairing_identification_mem _ _
theorem twoMonogonReverseBoundaryPairing_mem :
    twoMonogonReverseBoundaryPairing.identification ∈
      twoMonogonSphere.polygonalIdentifications
        twoMonogonSphere_isSurfaceValid :=
  pairing_identification_mem _ _
theorem mem_twoMonogon_polygonalIdentifications_iff
    (identification :
      PolygonGluing.Identification twoMonogonSphere.Face
        fun f => (twoMonogonSphere.boundary f).length) :
    identification ∈
        twoMonogonSphere.polygonalIdentifications
          twoMonogonSphere_isSurfaceValid ↔
      identification = twoMonogonBoundaryPairing.identification ∨
        identification = twoMonogonReverseBoundaryPairing.identification := by
  change identification ∈ Set.range BoundaryPairing.identification ↔ _
  constructor
  · rintro
      ⟨⟨source, target, hne, _hsource, _htarget, direction, hcompatible⟩, rfl⟩
    rcases twoMonogonBoundaryOccurrence_eq source with rfl | rfl
    · rcases twoMonogonBoundaryOccurrence_eq target with rfl | rfl
      · exact (hne rfl).elim
      · cases direction with
        | same => simp at hcompatible
        | opposite => exact Or.inl rfl
    · rcases twoMonogonBoundaryOccurrence_eq target with rfl | rfl
      · cases direction with
        | same => simp at hcompatible
        | opposite => exact Or.inr rfl
      · exact (hne rfl).elim
  · rintro (rfl | rfl)
    · exact twoMonogonBoundaryPairing_mem
    · exact twoMonogonReverseBoundaryPairing_mem
theorem twoMonogonPreHomeomorph_boundaryPairing_source
    (t : unitInterval) :
    twoMonogonPreHomeomorph
        (twoMonogonBoundaryPairing.identification.source.point t) =
      SurfaceCellComplex.sphereBoundaryPairing.identification.source.point t := by
  simp [twoMonogonBoundaryPairing, twoMonogonPositiveOccurrence,
    SurfaceCellComplex.sphereBoundaryPairing,
    SurfaceCellComplex.spherePositiveOccurrence, occurrenceSide,
    SurfaceCellComplex.occurrenceSide, PolygonGluing.Side.point]
  congr 2
theorem twoMonogonPreHomeomorph_boundaryPairing_target
    (t : unitInterval) :
    twoMonogonPreHomeomorph
        (twoMonogonBoundaryPairing.identification.target.point t) =
      SurfaceCellComplex.sphereBoundaryPairing.identification.target.point t := by
  simp [twoMonogonBoundaryPairing, twoMonogonNegativeOccurrence,
    SurfaceCellComplex.sphereBoundaryPairing,
    SurfaceCellComplex.sphereNegativeOccurrence, occurrenceSide,
    SurfaceCellComplex.occurrenceSide, PolygonGluing.Side.point]
  congr 2
theorem twoMonogonPreHomeomorph_reverseBoundaryPairing_source
    (t : unitInterval) :
    twoMonogonPreHomeomorph
        (twoMonogonReverseBoundaryPairing.identification.source.point t) =
      (SurfaceCellComplex.swapIdentification
        SurfaceCellComplex.sphereBoundaryPairing.identification).source.point t := by
  simp [twoMonogonReverseBoundaryPairing, twoMonogonNegativeOccurrence,
    SurfaceCellComplex.swapIdentification,
    SurfaceCellComplex.sphereBoundaryPairing,
    SurfaceCellComplex.sphereNegativeOccurrence, occurrenceSide,
    SurfaceCellComplex.occurrenceSide, PolygonGluing.Side.point]
  congr 2
theorem twoMonogonPreHomeomorph_reverseBoundaryPairing_target
    (t : unitInterval) :
    twoMonogonPreHomeomorph
        (twoMonogonReverseBoundaryPairing.identification.target.point t) =
      (SurfaceCellComplex.swapIdentification
        SurfaceCellComplex.sphereBoundaryPairing.identification).target.point t := by
  simp [twoMonogonReverseBoundaryPairing, twoMonogonPositiveOccurrence,
    SurfaceCellComplex.swapIdentification,
    SurfaceCellComplex.sphereBoundaryPairing,
    SurfaceCellComplex.spherePositiveOccurrence, occurrenceSide,
    SurfaceCellComplex.occurrenceSide, PolygonGluing.Side.point]
  congr 2
theorem twoMonogonPreHomeomorph_related
    {x y : twoMonogonSphere.PolygonalPreRealization}
    (hxy :
      twoMonogonSphere.PolygonalGluingRel
        twoMonogonSphere_isSurfaceValid x y) :
    SurfaceCellComplex.sphere.PolygonalGluingRel
      SurfaceCellComplex.sphere_occurrencePairingValid
      (twoMonogonPreHomeomorph x) (twoMonogonPreHomeomorph y) := by
  change Relation.EqvGen
    (PolygonGluing.Generator
      (twoMonogonSphere.polygonalIdentifications
        twoMonogonSphere_isSurfaceValid)) x y at hxy
  change Relation.EqvGen
    (PolygonGluing.Generator
      (SurfaceCellComplex.sphere.polygonalIdentifications
        SurfaceCellComplex.sphere_occurrencePairingValid))
      (twoMonogonPreHomeomorph x) (twoMonogonPreHomeomorph y)
  induction hxy with
  | rel _ _ hgenerator =>
      cases hgenerator with
      | glue identification hidentification t =>
          rw [mem_twoMonogon_polygonalIdentifications_iff] at hidentification
          rcases hidentification with rfl | rfl
          · rw [twoMonogonPreHomeomorph_boundaryPairing_source,
              twoMonogonPreHomeomorph_boundaryPairing_target]
            exact PolygonGluing.related_of_mem
              SurfaceCellComplex.sphereBoundaryPairing.identification
              SurfaceCellComplex.sphereBoundaryPairing_mem t
          · rw [twoMonogonPreHomeomorph_reverseBoundaryPairing_source,
              twoMonogonPreHomeomorph_reverseBoundaryPairing_target]
            exact PolygonGluing.related_of_mem
              (SurfaceCellComplex.swapIdentification
                SurfaceCellComplex.sphereBoundaryPairing.identification)
              (SurfaceCellComplex.swapIdentification_mem_polygonalIdentifications
                SurfaceCellComplex.sphere_occurrencePairingValid
                SurfaceCellComplex.sphereBoundaryPairing_mem) t
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
theorem twoMonogonPreHomeomorph_symm_related
    {x y : SurfaceCellComplex.sphere.PolygonalPreRealization}
    (hxy :
      SurfaceCellComplex.sphere.PolygonalGluingRel
        SurfaceCellComplex.sphere_occurrencePairingValid x y) :
    twoMonogonSphere.PolygonalGluingRel
      twoMonogonSphere_isSurfaceValid
      (twoMonogonPreHomeomorph.symm x)
      (twoMonogonPreHomeomorph.symm y) := by
  change Relation.EqvGen
    (PolygonGluing.Generator
      (SurfaceCellComplex.sphere.polygonalIdentifications
        SurfaceCellComplex.sphere_occurrencePairingValid)) x y at hxy
  change Relation.EqvGen
    (PolygonGluing.Generator
      (twoMonogonSphere.polygonalIdentifications
        twoMonogonSphere_isSurfaceValid))
      (twoMonogonPreHomeomorph.symm x)
      (twoMonogonPreHomeomorph.symm y)
  induction hxy with
  | rel _ _ hgenerator =>
      cases hgenerator with
      | glue identification hidentification t =>
          rw [SurfaceCellComplex.mem_sphere_polygonalIdentifications_iff] at hidentification
          rcases hidentification with rfl | rfl
          · rw [← twoMonogonPreHomeomorph_boundaryPairing_source,
              ← twoMonogonPreHomeomorph_boundaryPairing_target]
            simp only [Homeomorph.symm_apply_apply]
            exact PolygonGluing.related_of_mem
              twoMonogonBoundaryPairing.identification
              twoMonogonBoundaryPairing_mem t
          · rw [← twoMonogonPreHomeomorph_reverseBoundaryPairing_source,
              ← twoMonogonPreHomeomorph_reverseBoundaryPairing_target]
            simp only [Homeomorph.symm_apply_apply]
            exact PolygonGluing.related_of_mem
              twoMonogonReverseBoundaryPairing.identification
              twoMonogonReverseBoundaryPairing_mem t
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
theorem twoMonogonPreHomeomorph_related_iff
    (x y : twoMonogonSphere.PolygonalPreRealization) :
    twoMonogonSphere.PolygonalGluingRel
        twoMonogonSphere_isSurfaceValid x y ↔
      SurfaceCellComplex.sphere.PolygonalGluingRel
        SurfaceCellComplex.sphere_occurrencePairingValid
        (twoMonogonPreHomeomorph x) (twoMonogonPreHomeomorph y) := by
  constructor
  · exact twoMonogonPreHomeomorph_related
  · intro hxy
    have hback := twoMonogonPreHomeomorph_symm_related hxy
    simpa only [Homeomorph.symm_apply_apply] using hback
noncomputable def twoMonogonRealizationHomeomorph :
    twoMonogonSphere.PolygonalRealization
        twoMonogonSphere_isSurfaceValid ≃ₜ
      SurfaceCellComplex.sphere.PolygonalRealization
        SurfaceCellComplex.sphere_occurrencePairingValid :=
  PolygonGluing.realizationCongr twoMonogonPreHomeomorph
    twoMonogonPreHomeomorph_related_iff
noncomputable def twoMonogonSphereRepresentativeHomeomorph :
    twoMonogonSphere.PolygonalRealization
        twoMonogonSphere_isSurfaceValid ≃ₜ SphereRepresentative :=
  twoMonogonRealizationHomeomorph.trans
    SurfaceCellComplex.spherePolygonalRealizationHomeomorph
end FiniteCyclicPresentation
namespace NormalForm
noncomputable def canonicalSphereRealizationHomeomorph :
    (canonicalPresentation .sphere).PolygonalRealization
        (canonicalPresentation_isSurfaceValid .sphere trivial) ≃ₜ
      SphereRepresentative :=
  FiniteCyclicPresentation.twoMonogonSphereRepresentativeHomeomorph
end NormalForm
end LeanEval.Topology.ClassificationOfSurfaces
end

section

open LeanEval.Topology.ClassificationOfSurfaces FiniteCyclicPresentation
open SurfaceCellComplex (SignedDart)

namespace SurfaceWordAlphabet

private theorem internal_of_distinct {P : FiniteCyclicPresentation}
    (a b : P.BoundaryOccurrence) (hne : a ≠ b) (he : b.edge = a.edge) :
    ¬ P.IsBoundaryEdge a.edge := by
  have ha := (P.mem_edgeOccurrences a.edge a).mpr rfl
  have hb := (P.mem_edgeOccurrences a.edge b).mpr he
  have h := Finset.one_lt_card.mpr ⟨a,ha,b,hb,hne⟩
  intro hbound
  change P.edgeMultiplicity a.edge = 1 at hbound
  rw [P.edgeMultiplicity_eq_card_edgeOccurrences] at hbound
  omega

def sidePairs (P : FiniteCyclicPresentation) (x y : P.PolygonalPreRealization) : Prop :=
  ∃ a b : P.BoundaryOccurrence, a ≠ b ∧ b.edge = a.edge ∧ ∃ t : unitInterval,
    x = (P.occurrenceSide a).point t ∧
    y = (P.occurrenceSide b).point (if b.dart = a.dart then t else unitInterval.symm t)

/-- For a valid finite cyclic presentation, the desk's sign comparison is exactly
the parameter direction of each elementary boundary identification. -/
theorem generator_iff (P : FiniteCyclicPresentation) (valid : P.IsSurfaceValid)
    (x y : P.PolygonalPreRealization) :
    PolygonGluing.Generator (P.polygonalIdentifications valid) x y ↔ sidePairs P x y := by
  constructor
  · rintro ⟨id,⟨pair,rfl⟩,t⟩
    rcases pair with ⟨a,b,hne,ha,hb,dir,hdir⟩
    cases dir with
    | same =>
      change b.dart = a.dart at hdir
      refine ⟨a,b,hne,congrArg edgeOfDart hdir,t,rfl,?_⟩
      rw [if_pos hdir]; rfl
    | opposite =>
      change b.dart = a.dart.flip at hdir
      have hf (d : P.Dart) : d.flip ≠ d := by cases d <;> simp [SignedDart.flip]
      have he : b.edge = a.edge := by
        change edgeOfDart b.dart = edgeOfDart a.dart
        rw [hdir]; cases a.dart <;> rfl
      refine ⟨a,b,hne,he,t,rfl,?_⟩
      rw [if_neg (show b.dart ≠ a.dart from hdir ▸ hf _)]; rfl
  · rintro ⟨a,b,hne,he,t,rfl,rfl⟩
    have ha := internal_of_distinct a b hne he
    have hb : ¬ P.IsBoundaryEdge b.edge := he ▸ ha
    by_cases same : b.dart = a.dart
    · rw [if_pos same]
      let pair : P.BoundaryPairing := ⟨a,b,hne,ha,hb,.same,same⟩
      exact PolygonGluing.Generator.glue pair.identification (pairing_identification_mem valid pair) t
    · rw [if_neg same]
      have comp : b.dart = a.dart.flip := by
        change edgeOfDart b.dart = edgeOfDart a.dart at he
        cases ha' : a.dart <;> cases hb' : b.dart <;> simp_all [edgeOfDart,SignedDart.flip]
      let pair : P.BoundaryPairing := ⟨a,b,hne,ha,hb,.opposite,comp⟩
      exact PolygonGluing.Generator.glue pair.identification (pairing_identification_mem valid pair) t

end SurfaceWordAlphabet
end

section
open LeanEval.Topology.ClassificationOfSurfaces FiniteCyclicPresentation
open SurfaceCellComplex (SignedDart)
namespace PoincareRawPolygon
open Set
noncomputable section
abbrev D := Metric.closedBall (0 : ℂ) 1
abbrev I := Icc (0:ℝ) 1
noncomputable def z (t : ℝ) : D := ⟨Real.fourierChar t,(Real.fourierChar t).2.le⟩
abbrev L (n : ℕ) := Fin n × Bool
abbrev Ws (n : ℕ) := List (List (L n))
abbrev Family := Σ n : ℕ, Ws n
abbrev Face {n : ℕ} (w : Ws n) := Fin w.length
abbrev Occ {n : ℕ} (w : Ws n) := Σ f : Face w, Fin (w.get f).length
abbrev X {n : ℕ} (w : Ws n) := Face w × D
def lab {n : ℕ} {w : Ws n} (o : Occ w) : L n := (w.get o.1).get o.2
def point {n : ℕ} {w : Ws n} (o : Occ w) (t : I) : X w :=
  (o.1,z ((o.2+t)/(w.get o.1).length))
def Raw {n : ℕ} (w : Ws n) (a b : X w) :=
  ∃ (i : Fin (w.get a.1).length) (j : Fin (w.get b.1).length),
    (a.1 ≠ b.1 ∨ i.val ≠ j.val) ∧ ((w.get a.1).get i).1 = ((w.get b.1).get j).1 ∧
    ∃ t : I, a.2 = z ((i+t)/(w.get a.1).length) ∧ b.2 =
      z ((j + if ((w.get a.1).get i).2 = ((w.get b.1).get j).2 then (t:ℝ) else 1-t)/(w.get b.1).length)

def key {n : ℕ} {w : Ws n} (o : Occ w) : ℕ × ℕ := (o.1.val,o.2.val)
theorem key_inj {n : ℕ} {w : Ws n} : Function.Injective (key (w:=w)) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  have h1 : i=i' := Fin.ext (congrArg Prod.fst h)
  subst i'
  have h2 : j=j' := Fin.ext (congrArg Prod.snd h)
  subst j'
  rfl

def disk (n : ℕ) : PolygonCell n ≃ₜ D where
  toFun x := ⟨x.val,x.property⟩
  invFun x := ⟨x.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := PolygonCell.continuous_val.subtype_mk _
  continuous_invFun := continuous_induced_rng.2 continuous_subtype_val

theorem disk_side {n : ℕ} (i : Fin n) (t : I) :
    disk n (PolygonCell.side i t) = z ((i+t)/n) := by
  apply Subtype.ext
  change ((Circle.exp (PolygonCell.sideAngle i t)):ℂ) = (Real.fourierChar _ :ℂ)
  rw [Real.fourierChar_apply']
  congr 2
  dsimp [PolygonCell.sideAngle]
  ring

def code {n : ℕ} : SignedDart (Fin n) → Fin n × Bool
  | .pos e => (e,false)
  | .neg e => (e,true)
theorem code_fst {n : ℕ} (d : SignedDart (Fin n)) : (code d).1 = edgeOfDart d := by cases d <;> rfl
theorem code_inj {n : ℕ} : Function.Injective (code (n:=n)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [code,Fin.ext_iff]
theorem flags {n : ℕ} (a b : SignedDart (Fin n)) (he : edgeOfDart b=edgeOfDart a) :
    b=a ↔ (code a).2=(code b).2 := by
  constructor
  · rintro rfl; rfl
  · intro h
    exact (code_inj (Prod.ext (by simpa only [code_fst,he]) h.symm))

variable (P : FiniteCyclicPresentation)
def words : Ws P.edgeCount := P.faces.map (List.map code)
def fi : P.Face ≃ Face (words P) := finCongr (by simp [words])
theorem word_eq (f : P.Face) : (words P).get (fi P f) = (P.boundary f).map code := by
  change (P.faces.map (List.map code))[f.val] = _
  rw [List.getElem_map]
  rfl
def oi : P.BoundaryOccurrence ≃ Occ (words P) :=
  Equiv.sigmaCongr (fi P) (fun f => finCongr (by rw [word_eq,List.length_map]))
theorem lab_oi (o : P.BoundaryOccurrence) : lab (oi P o) = code o.dart := by
  obtain ⟨f,i⟩ := o
  have hi : i.val < ((P.faces.map (List.map code))[f.val]).length := by
    simpa [boundary,List.get_eq_getElem] using i.isLt
  change (((P.faces.map (List.map code))[f.val])[i.val]'hi) = code (P.faces[f.val][i.val])
  simp only [List.getElem_map]

def pre₀ : P.PolygonalPreRealization ≃ₜ P.Face × D where
  toFun p := (p.1,disk _ p.2)
  invFun x := ⟨x.1,(disk _).symm x.2⟩
  left_inv p := by obtain ⟨i,x⟩ := p; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_sigma (fun f => continuous_const.prodMk (disk (P.boundary f).length).continuous)
  continuous_invFun := continuous_prod_of_discrete_left.mpr (fun i => continuous_sigmaMk.comp (disk (P.boundary i).length).symm.continuous)

def pre : P.PolygonalPreRealization ≃ₜ X (words P) :=
  (pre₀ P).trans ((Homeomorph.mk (fi P) continuous_of_discreteTopology continuous_of_discreteTopology).prodCongr (.refl D))

theorem marked (o : P.BoundaryOccurrence) (t : I) :
    pre P ((P.occurrenceSide o).point t) = point (oi P o) t := by
  refine Prod.ext ?_ ?_
  · rfl
  · change disk _ (PolygonCell.side o.2 t) = z (((oi P o).2+t)/((words P).get (fi P o.1)).length)
    rw [disk_side,word_eq,List.length_map]
    rfl

def Pair {n : ℕ} (w : Ws n) (x y : X w) := ∃ o p : Occ w, o≠p ∧ (lab o).1=(lab p).1 ∧ ∃ t : I,
  x = point o t ∧ y = point p (if (lab o).2=(lab p).2 then t else unitInterval.symm t)
theorem pair_raw {n : ℕ} (w : Ws n) (x y : X w) : Pair w x y ↔ Raw w x y := by
  constructor
  · rintro ⟨o,p,hd,hl,t,rfl,rfl⟩
    refine ⟨o.2,p.2,?_,hl,t,rfl,?_⟩
    · by_contra! h
      exact hd (key_inj (Prod.ext (congrArg Fin.val h.1) h.2))
    · change z _ = z _
      have hcoe : ((if (lab o).2=(lab p).2 then t else unitInterval.symm t : I):ℝ) = (if (lab o).2=(lab p).2 then (t:ℝ) else 1-t) := by split <;> rfl
      exact congrArg (fun r : ℝ => z ((p.2+r)/(w.get p.1).length)) hcoe
  · rcases x with ⟨f,x⟩
    rcases y with ⟨g,y⟩
    rintro ⟨i,j,hd,hl,t,hx,hy⟩
    refine ⟨⟨f,i⟩,⟨g,j⟩,?_,hl,t,Prod.ext rfl hx,?_⟩
    · intro eq
      rcases hd with h|h
      · exact h (congrArg Sigma.fst eq)
      · exact h (congrArg (fun o : Occ _ => o.2.val) eq)
    · refine Prod.ext ?_ ?_
      · rfl
      change y = z ((j+((if (lab (⟨f,i⟩:Occ w)).2=(lab (⟨g,j⟩:Occ w)).2 then t else unitInterval.symm t : I):ℝ))/(w.get g).length)
      change y = z ((j+((if ((w.get f).get i).2=((w.get g).get j).2 then t else unitInterval.symm t : I):ℝ))/(w.get g).length)
      by_cases he : ((w.get f).get i).2=((w.get g).get j).2
      · simpa only [lab,if_pos he] using hy
      · simpa only [lab,if_neg he,unitInterval.coe_symm_eq] using hy

theorem compare (valid : P.IsSurfaceValid) (x y : P.PolygonalPreRealization) :
    PolygonGluing.Generator (P.polygonalIdentifications valid) x y ↔ Raw (words P) (pre P x) (pre P y) := by
  rw [SurfaceWordAlphabet.generator_iff,← pair_raw]
  constructor
  · rintro ⟨a,b,hd,hl,t,rfl,rfl⟩
    refine ⟨oi P a,oi P b,(oi P).injective.ne hd,?_,t,marked P a t,?_⟩
    · rw [lab_oi,lab_oi,code_fst,code_fst]
      exact hl.symm
    · simp only [marked,lab_oi,flags a.dart b.dart hl]
  · rintro ⟨a,b,hd,hl,t,hx,hy⟩
    obtain ⟨a,rfl⟩ := (oi P).surjective a
    obtain ⟨b,rfl⟩ := (oi P).surjective b
    rw [lab_oi,lab_oi,code_fst,code_fst] at hl
    have hle : b.edge=a.edge := hl.symm
    refine ⟨a,b,fun h => hd (congrArg (oi P) h),hle,t,(pre P).injective (hx.trans (marked P a t).symm),?_⟩
    apply (pre P).injective
    simpa only [marked,flags a.dart b.dart hle,lab_oi] using hy

def surface (h : P.IsSurfaceValid) : P.PolygonalRealization h ≃ₜ Quot (Raw (words P)) :=
  (quotEqvGenHomeomorph _).symm.trans (Homeomorph.Quot.congr (pre P) (compare P h))



abbrev raw (P : FiniteCyclicPresentation) : Family := ⟨P.edgeCount,words P⟩
abbrev space (F : Family) := Quot (Raw F.2)
def home (P : FiniteCyclicPresentation) (h : P.IsSurfaceValid) : P.PolygonalRealization h ≃ₜ space (raw P) := surface P h

end
end PoincareRawPolygon
end

section

open LeanEval.Topology.ClassificationOfSurfaces FiniteCyclicPresentation
namespace CanonicalEndpoints
theorem two_monogons :
    Nonempty (PoincareRawPolygon.space ⟨1,[[(0,false)],[(0,true)]]⟩ ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  exact ⟨(PoincareRawPolygon.home twoMonogonSphere twoMonogonSphere_isSurfaceValid).symm.trans
    NormalForm.canonicalSphereRealizationHomeomorph⟩
end CanonicalEndpoints
end

section

/-! Compress the alphabet of a finite signed polygon, retaining every used edge and its sign. -/
namespace SurfaceWordAlphabet

theorem finite_alphabet (w : List (ℕ × Bool)) :
    ∃ (n : ℕ) (name : Fin n ↪ ℕ) (v : List (Fin n × Bool)),
      v.map (fun x => (name x.1,x.2)) = w ∧ ∀ j : Fin n, ∃ b : Bool, (j,b) ∈ v := by
  classical
  let label (i : Fin w.length) := (w.get i).1
  let S := Finset.univ.image label
  let code := Fintype.equivFin (↥S)
  let name : Fin (Fintype.card (↥S)) ↪ ℕ :=
    code.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have mem (i : Fin w.length) : label i ∈ S := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let token (i : Fin w.length) := (code ⟨label i,mem i⟩,(w.get i).2)
  refine ⟨_,name,List.ofFn token,?_,?_⟩
  · rw [List.map_ofFn]
    calc
      _ = List.ofFn (fun i : Fin w.length => w.get i) := by
        congr 1
        funext i
        change (↑(code.symm (code ⟨label i,mem i⟩)),(w.get i).2) = w.get i
        simp [label]
      _ = w := List.ofFn_get w
  · intro j
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (show (code.symm j).val ∈ S from (code.symm j).property)
    refine ⟨(w.get i).2,List.mem_ofFn.mpr ⟨i,?_⟩⟩
    change (code ⟨label i,mem i⟩,(w.get i).2) = (j,(w.get i).2)
    have h : (⟨label i,mem i⟩ : ↥S) = code.symm j := Subtype.ext hi
    rw [h,code.apply_symm_apply]

def pairing {E : Type} (w : List (E × Bool))
    (z : ℝ → Metric.closedBall (0 : ℂ) 1) (u v : Metric.closedBall (0 : ℂ) 1) : Prop :=
  ∃ i j : Fin w.length, i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Set.Icc (0 : ℝ) 1, u = z ((i+t)/w.length) ∧
      v = z ((j+if (w.get i).2 = (w.get j).2 then (t:ℝ) else 1-t)/w.length)

/-- An injective relabeling leaves the gluing relation itself unchanged. -/
theorem pairing_rename {E F : Type} (name : E ↪ F) (w : List (E × Bool))
    (z : ℝ → Metric.closedBall (0 : ℂ) 1) (u v : Metric.closedBall (0 : ℂ) 1) :
    pairing (w.map (fun x => (name x.1,x.2))) z u v ↔ pairing w z u v := by
  let f (x : E × Bool) := (name x.1,x.2)
  let e := finCongr (List.length_map (f := f) (as := w))
  have hget (i : Fin (w.map f).length) : (w.map f).get i = f (w.get (e i)) := by
    simp [List.get_eq_getElem,e]
  constructor
  · rintro ⟨i,j,hij,he,t,hu,hv⟩
    change (w.map f)[i].1 = (w.map f)[j].1 at he
    refine ⟨e i,e j,fun eq => hij (e.injective eq),?_,t,?_,?_⟩
    · exact name.injective (by simpa [List.get_eq_getElem,e,f] using he)
    · simpa [e,f] using hu
    · simpa [List.get_eq_getElem,e,f] using hv
  · rintro ⟨i,j,hij,he,t,hu,hv⟩
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    refine ⟨i,j,fun eq => hij (congrArg e eq),?_,t,?_,?_⟩
    · simpa [List.get_eq_getElem,e,f] using congrArg name he
    · simpa [e,f] using hu
    · simpa [List.get_eq_getElem,e,f] using hv

/-- Counting an edge in the finite alphabet agrees with the desk's multiplicity test
after restoring its original name. -/
theorem count_named {n : ℕ} (name : Fin n ↪ ℕ) (v : List (Fin n × Bool)) (j : Fin n) :
    (v.map Prod.fst).count j =
      ((v.map (fun x => (name x.1,x.2))).filter (fun a => a.1 == name j)).length := by
  induction v with
  | nil => simp
  | cons a v ih =>
    by_cases h : a.1 = j
    · simp [List.count_cons, h, ih]
    · have hne : name a.1 ≠ name j := fun eq => h (name.injective eq)
      simp [List.count_cons, h, hne, ih]

end SurfaceWordAlphabet
end

section

namespace SurfaceBoundarySuffix
variable {X : Type} [TopologicalSpace X] (z : ℝ → X)

def positive (c n : ℕ) (x y : X) : Prop :=
  let L : ℝ := c+3*n
  ∃ i : Fin n, ∃ t : unitInterval, x = z ((c+3*i+t)/L) ∧ y = z ((c+3*i+3-(t:ℝ))/L)

def negative (c n : ℕ) (x y : X) : Prop :=
  let L : ℝ := c+3*n
  ∃ j : Fin n, ∃ t : unitInterval, x = z (-(3*j+t)/L) ∧ y = z (-(3*j+3-(t:ℝ))/L)

private theorem reversed (period : ∀ u, z (u+1) = z u) (c : ℕ) {n : ℕ}
    (i : Fin n) (t : unitInterval) :
    let L : ℝ := c+3*n
    z ((c+3*i+t)/L) = z (-(3*i.rev+3-(t:ℝ))/L) ∧
    z ((c+3*i+3-(t:ℝ))/L) = z (-(3*i.rev+t)/L) := by
  have sum : i.rev.val + i.val + 1 = n := by
    change n - (i.val+1) + i.val + 1 = n
    omega
  have sumR : (i.rev.val:ℝ) + i.val + 1 = n := by exact_mod_cast sum
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have pos : 0 < (c:ℝ) + 3*n := by positivity
  dsimp only
  constructor <;> refine Eq.trans ?_ (period _) <;> apply congrArg z <;>
    field_simp [ne_of_gt pos] <;> linarith

/-- Reversing the order of hole blocks and traversing each cut the other way
identifies exactly the same boundary points, leaving every core gluing in place. -/
theorem suffix_iff (period : ∀ u, z (u+1) = z u) (c n : ℕ) (x y : X) :
    positive z c n x y ↔ negative z c n y x := by
  constructor
  · rintro ⟨i,t,rfl,rfl⟩
    obtain ⟨left,right⟩ := reversed z period c i t
    exact ⟨i.rev,t,right,left⟩
  · rintro ⟨j,t,rfl,rfl⟩
    obtain ⟨left,right⟩ := reversed z period c j.rev t
    exact ⟨j.rev,t,by simpa using left.symm,by simpa using right.symm⟩

theorem preserve_core (period : ∀ u, z (u+1) = z u) (r : X → X → Prop) (c n : ℕ) :
    Nonempty (Quot (fun x y => r x y ∨ positive z c n x y) ≃ₜ
      Quot (fun x y => r x y ∨ negative z c n x y)) := by
  let p x y := r x y ∨ positive z c n x y
  let m x y := r x y ∨ negative z c n x y
  have forward (x y : X) (h : p x y) : Quot.mk m x = Quot.mk m y := by
    rcases h with h|h
    · exact Quot.sound (Or.inl h : m x y)
    · exact Eq.symm (Quot.sound (Or.inr ((suffix_iff z period c n x y).mp h) : m y x))
  have backward (x y : X) (h : m x y) : Quot.mk p x = Quot.mk p y := by
    rcases h with h|h
    · exact Quot.sound (Or.inl h : p x y)
    · exact Eq.symm (Quot.sound (Or.inr ((suffix_iff z period c n y x).mpr h) : p y x))
  exact ⟨{
    toFun := Quot.lift (Quot.mk m) forward
    invFun := Quot.lift (Quot.mk p) backward
    left_inv := fun u => Quot.inductionOn u (fun _ => rfl)
    right_inv := fun u => Quot.inductionOn u (fun _ => rfl)
    continuous_toFun := continuous_quot_lift _ continuous_quot_mk
    continuous_invFun := continuous_quot_lift _ continuous_quot_mk }⟩

end SurfaceBoundarySuffix
end

section

namespace SurfaceBoundarySuffix
variable {X : Type} [TopologicalSpace X] (z : ℝ → X)

def pair (w : List (ℕ × Bool)) (i j : Fin w.length) (u v : X) : Prop :=
  i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧ ∃ t : unitInterval,
    u=z ((i+t)/w.length) ∧ v=z ((j+if (w.get i).2=(w.get j).2 then (t:ℝ) else 1-t)/w.length)

def front (w : List (ℕ × Bool)) (c : ℕ) (x y : X) :=
  ∃ i j : Fin w.length, i.val < c ∧ j.val < c ∧ pair z w i j x y

/-- The initial c sides can have arbitrary gluings; the remaining sides form n boundary triples. -/
def suffixSpelling (w : List (ℕ × Bool)) (c n : ℕ) : Prop :=
  w.length = c+3*n ∧ ∀ i j : Fin w.length, i ≠ j → c ≤ i.val →
  ((w.get i).1=(w.get j).1 ↔ c ≤ j.val ∧ (i.val-c)/3=(j.val-c)/3 ∧
    (i.val-c)%3 ≠ 1 ∧ (j.val-c)%3 ≠ 1) ∧
  ((w.get i).1=(w.get j).1 → (w.get i).2 ≠ (w.get j).2)

theorem split_suffix (w : List (ℕ × Bool)) (c n : ℕ) (cert : suffixSpelling w c n)
    (x y : X) :
    (∃ i j, pair z w i j x y) ↔ front z w c x y ∨ positive z c n x y ∨ positive z c n y x := by
  obtain ⟨hlen,rule⟩ := cert
  have denom : (w.length : ℝ) = c+3*(n:ℝ) := by exact_mod_cast hlen
  constructor
  · rintro ⟨i,j,ne,he,t,rfl,rfl⟩
    by_cases hi : c ≤ i.val
    · obtain ⟨h₁,h₂⟩ := rule i j ne hi
      rw [if_neg (h₂ he)]
      obtain ⟨hj,hd,hu,hv⟩ := h₁.mp he
      let q : Fin n := ⟨(i.val-c)/3,by have := i.isLt; omega⟩
      have hne : i.val ≠ j.val := fun h => ne (Fin.ext h)
      have ord : (i.val=c+3*q.val ∧ j.val=c+3*q.val+2) ∨
          (j.val=c+3*q.val ∧ i.val=c+3*q.val+2) := by dsimp [q]; omega
      rcases ord with ⟨hi,hj⟩|⟨hj,hi⟩
      · refine Or.inr (Or.inl ⟨q,t,?_,?_⟩) <;> simp [hi,hj,denom] <;> congr 1 <;> ring
      · refine Or.inr (Or.inr ⟨q,unitInterval.symm t,?_,?_⟩) <;> simp [hi,hj,denom,unitInterval.symm] <;> congr 1 <;> ring
    · have hj : j.val < c := by
        by_contra! h
        exact hi (((rule j i ne.symm h).1.mp he.symm).1)
      exact Or.inl ⟨i,j,by omega,hj,ne,he,t,rfl,rfl⟩
  · have block (q : Fin n) (t : unitInterval) :
        let u := z ((c+3*q+t)/(c+3*n))
        let v := z ((c+3*q+3-(t:ℝ))/(c+3*n))
        (∃ i j,pair z w i j u v) ∧ (∃ i j,pair z w i j v u) := by
      let i : Fin w.length := ⟨c+3*q.val,by have := q.isLt; omega⟩
      let j : Fin w.length := ⟨c+3*q.val+2,by have := q.isLt; omega⟩
      have ne : i ≠ j := by intro h; have := congrArg Fin.val h; dsimp [i,j] at this; omega
      obtain ⟨h₁,h₂⟩ := rule i j ne (by dsimp [i]; omega)
      have he := h₁.mpr (by dsimp [i,j]; omega)
      dsimp only
      constructor
      · refine ⟨i,j,ne,he,t,?_,?_⟩ <;> simp only [if_neg (h₂ he),denom] <;> simp [i,j] <;> congr 1 <;> ring
      · refine ⟨j,i,ne.symm,he.symm,unitInterval.symm t,?_,?_⟩ <;> simp only [if_neg (h₂ he).symm,denom] <;> simp [i,j,unitInterval.symm] <;> congr 1 <;> ring
    rintro (⟨i,j,_,_,h⟩|⟨q,t,rfl,rfl⟩|⟨q,t,rfl,rfl⟩)
    · exact ⟨i,j,h⟩
    · exact (block q t).1
    · exact (block q t).2


/-- Normal boundary blocks can be recognized without reflecting or changing the
quotient on the preceding sides. The periodic parameter deals with the chosen
negative convention for boundary components in the canonical surface. -/
theorem recognize_suffix (period : ∀ u, z (u+1) = z u)
    (w : List (ℕ × Bool)) (c n : ℕ) (cert : suffixSpelling w c n) :
    Nonempty (Quot (fun x y => ∃ i j, pair z w i j x y) ≃ₜ
      Quot (fun x y => front z w c x y ∨ negative z c n x y)) := by
  let r x y := front z w c x y ∨ positive z c n x y ∨ positive z c n y x
  let m x y := front z w c x y ∨ positive z c n x y
  have fw x y (h : r x y) : Quot.mk m x = Quot.mk m y := by
    rcases h with h|h|h
    · exact Quot.sound (Or.inl h : m x y)
    · exact Quot.sound (Or.inr h : m x y)
    · exact Eq.symm (Quot.sound (Or.inr h : m y x))
  have bw x y (h : m x y) : Quot.mk r x = Quot.mk r y := by
    rcases h with h|h
    · exact Quot.sound (Or.inl h : r x y)
    · exact Quot.sound (Or.inr (Or.inl h) : r x y)
  let e : Quot r ≃ₜ Quot m := {
    toFun := Quot.lift (Quot.mk m) fw
    invFun := Quot.lift (Quot.mk r) bw
    left_inv := fun u => Quot.inductionOn u (fun _ => rfl)
    right_inv := fun u => Quot.inductionOn u (fun _ => rfl)
    continuous_toFun := continuous_quot_lift _ continuous_quot_mk
    continuous_invFun := continuous_quot_lift _ continuous_quot_mk }
  obtain ⟨f⟩ := preserve_core z period (front z w c) c n
  exact ⟨((Homeomorph.Quot.congrRight (split_suffix z w c n cert)).trans e).trans f⟩

end SurfaceBoundarySuffix
end

section

namespace SurfaceBoundarySuffix
variable {X : Type} [TopologicalSpace X] (z : ℝ → X)
def handles  (p n : ℕ) (x y : X) :=
  ∃ q : Fin p, ∃ t : unitInterval,
    (x = z ((4*q+t)/(4*p+3*n)) ∧ y = z ((4*q+3-(t:ℝ))/(4*p+3*n))) ∨
    (x = z ((4*q+1+t)/(4*p+3*n)) ∧ y = z ((4*q+4-(t:ℝ))/(4*p+3*n)))

private theorem four_positions (i j : ℕ) (hne : i ≠ j)
    (hdiv : i/4 = j/4) (hmod : i%2 = j%2) :
    let q := i/4
    (i=4*q ∧ j=4*q+2) ∨ (i=4*q+1 ∧ j=4*q+3) ∨
    (j=4*q ∧ i=4*q+2) ∨ (j=4*q+1 ∧ i=4*q+3) := by
  dsimp
  omega


def handlePrefix (w : List (ℕ × Bool)) (p : ℕ) : Prop :=
  ∀ i j : Fin w.length, i.val < 4*p → j.val < 4*p → i ≠ j →
    ((w.get i).1 = (w.get j).1 ↔ (i.val / 4 = j.val / 4 ∧ i.val % 2 = j.val % 2)) ∧
    ((w.get i).1 = (w.get j).1 → (w.get i).2 ≠ (w.get j).2)

theorem handle_front (p n : ℕ) (w : List (ℕ × Bool)) (hlen : w.length=4*p+3*n)
    (cert : handlePrefix w p) (x y : X) :
    front z w (4*p) x y ↔ handles z p n x y ∨ handles z p n y x := by
  have denom : (w.length : ℝ) = 4*p+3*(n:ℝ) := by exact_mod_cast hlen
  constructor
  · rintro ⟨i,j,hi,hj,hij,he,t,rfl,rfl⟩
    have cp := cert i j hi hj hij
    rw [if_neg (cp.2 he)]
    obtain ⟨hd,hm⟩ := cp.1.mp he
    let q : Fin p := ⟨i.val/4,by omega⟩
    have four := four_positions i.val j.val (fun h => hij (Fin.ext h)) hd hm
    change (_ = 4*q.val ∧ _ = 4*q.val+2) ∨ (_ = 4*q.val+1 ∧ _ = 4*q.val+3) ∨
      (_ = 4*q.val ∧ _ = 4*q.val+2) ∨ (_ = 4*q.val+1 ∧ _ = 4*q.val+3) at four
    rcases four with ⟨hi,hj⟩|⟨hi,hj⟩|⟨hj,hi⟩|⟨hj,hi⟩
    · refine Or.inl ⟨q,t, Or.inl ⟨?_,?_⟩⟩ <;> simp [denom,hi,hj] <;> congr 1 <;> ring
    · refine Or.inl ⟨q,t, Or.inr ⟨?_,?_⟩⟩ <;> simp [denom,hi,hj] <;> congr 1 <;> ring
    · refine Or.inr ⟨q,unitInterval.symm t, Or.inl ⟨?_,?_⟩⟩ <;> simp [denom,hi,hj,unitInterval.symm] <;> congr 1 <;> ring
    · refine Or.inr ⟨q,unitInterval.symm t, Or.inr ⟨?_,?_⟩⟩ <;> simp [denom,hi,hj,unitInterval.symm] <;> congr 1 <;> ring
  · let side (q : Fin p) (k : ℕ) (hk : k < 4) : Fin w.length :=
      ⟨4*q.val+k,by have := q.isLt; omega⟩
    have make (q : Fin p) (k l : ℕ) (hk : k < 4) (hl : l < 4) (ne : k ≠ l)
        (par : k%2 = l%2) (t : unitInterval) :
        front z w (4*p) (z ((4*q+k+t)/(4*p+3*n))) (z ((4*q+l+(1-(t:ℝ)))/(4*p+3*n))) := by
      let i := side q k hk
      let j := side q l hl
      have hij : i ≠ j := by intro h; have := congrArg Fin.val h; dsimp [i,j,side] at this; omega
      have hi : i.val < 4*p := by dsimp [i,side]; have := q.isLt; omega
      have hj : j.val < 4*p := by dsimp [j,side]; have := q.isLt; omega
      have cp := cert i j hi hj hij
      have he : (w.get i).1 = (w.get j).1 := cp.1.mpr (by dsimp [i,j,side]; constructor <;> omega)
      refine ⟨i,j,hi,hj,hij,he,t,?_,?_⟩ <;> simp only [if_neg (cp.2 he),denom] <;> simp [i,j,side]
    rintro (⟨q,t,h|h⟩|⟨q,t,h|h⟩) <;> obtain ⟨rfl,rfl⟩ := h
    · convert make q 0 2 (by decide) (by decide) (by decide) (by decide) t using 2 <;> congr 1 <;> push_cast <;> ring
    · convert make q 1 3 (by decide) (by decide) (by decide) (by decide) t using 2 <;> congr 1 <;> push_cast <;> ring
    · convert make q 2 0 (by decide) (by decide) (by decide) (by decide) (unitInterval.symm t) using 2 <;> congr 1 <;> simp [unitInterval.symm] <;> ring
    · convert make q 3 1 (by decide) (by decide) (by decide) (by decide) (unitInterval.symm t) using 2 <;> congr 1 <;> simp [unitInterval.symm] <;> ring

end SurfaceBoundarySuffix
end

section
namespace SurfaceBoundarySuffix
variable {X : Type} [TopologicalSpace X] (z : ℝ → X)
def crosscaps (p n : ℕ) (x y : X) :=
  ∃ q : Fin p, ∃ t : unitInterval, x = z ((2*q+t)/(2*p+3*n)) ∧ y = z ((2*q+1+t)/(2*p+3*n))
def crosscapPrefix (w : List (ℕ × Bool)) (p : ℕ) : Prop :=
  ∀ i j : Fin w.length, i.val < 2*p → j.val < 2*p → i ≠ j →
    ((w.get i).1 = (w.get j).1 ↔ i.val / 2 = j.val / 2) ∧
    ((w.get i).1 = (w.get j).1 → (w.get i).2 = (w.get j).2)
theorem crosscap_front (p n : ℕ) (w : List (ℕ × Bool)) (hlen : w.length=2*p+3*n)
    (cert : crosscapPrefix w p) (x y : X) :
    front z w (2*p) x y ↔ crosscaps z p n x y ∨ crosscaps z p n y x := by
  have denom : (w.length : ℝ) = 2*p+3*(n:ℝ) := by exact_mod_cast hlen
  constructor
  · rintro ⟨i,j,hi,hj,ne,he,t,rfl,rfl⟩
    obtain ⟨h₁,h₂⟩ := cert i j hi hj ne
    rw [if_pos (h₂ he)]
    have same := h₁.mp he
    have hne : i.val ≠ j.val := fun eq => ne (Fin.ext eq)
    let q : Fin p := ⟨i.val/2,by omega⟩
    have pos : (i.val=2*q.val ∧ j.val=2*q.val+1) ∨ (j.val=2*q.val ∧ i.val=2*q.val+1) := by
      dsimp [q]; omega
    rcases pos with ⟨hi,hj⟩|⟨hj,hi⟩
    · refine Or.inl ⟨q,t,?_,?_⟩ <;> simp [hi,hj,denom]
    · refine Or.inr ⟨q,t,?_,?_⟩ <;> simp [hi,hj,denom]
  · have forward (q : Fin p) (t : unitInterval) :
        front z w (2*p) (z ((2*q+t)/(2*p+3*n))) (z ((2*q+1+t)/(2*p+3*n))) ∧
        front z w (2*p) (z ((2*q+1+t)/(2*p+3*n))) (z ((2*q+t)/(2*p+3*n))) := by
      let i : Fin w.length := ⟨2*q.val,by have := q.isLt; omega⟩
      let j : Fin w.length := ⟨2*q.val+1,by have := q.isLt; omega⟩
      have ne : i ≠ j := by intro h; have := congrArg Fin.val h; dsimp [i,j] at this; omega
      have hi : i.val < 2*p := by dsimp [i]; have := q.isLt; omega
      have hj : j.val < 2*p := by dsimp [j]; have := q.isLt; omega
      obtain ⟨h₁,h₂⟩ := cert i j hi hj ne
      have he := h₁.mpr (by dsimp [i,j]; omega)
      constructor
      · refine ⟨i,j,hi,hj,ne,he,t,?_,?_⟩ <;> simp only [if_pos (h₂ he),denom] <;> simp [i,j]
      · refine ⟨j,i,hj,hi,ne.symm,he.symm,t,?_,?_⟩ <;> simp only [if_pos (h₂ he).symm,denom] <;> simp [i,j]
    rintro (⟨q,t,rfl,rfl⟩|⟨q,t,rfl,rfl⟩)
    · exact (forward q t).1
    · exact (forward q t).2

end SurfaceBoundarySuffix
end

section
namespace SurfaceCanonicalSpelling

theorem packed_length {α : Type*} {k : ℕ} (b : ℕ → List α) (size : ∀ q, (b q).length=k) (p : ℕ) :
    ((List.range p).flatMap b).length = p*k := by
  induction p with
  | zero => simp
  | succ p ih => simp [List.range_succ,List.flatMap_append,ih,size,Nat.succ_mul]

theorem packed_get {α : Type*} {k : ℕ} (b : ℕ → List α) (size : ∀ q, (b q).length=k)
    (hk : 0<k) (p i : ℕ) (hi : i < ((List.range p).flatMap b).length) :
    ((List.range p).flatMap b)[i] = (b (i/k))[i%k]'(by rw [size]; exact Nat.mod_lt i hk) := by
  induction p with
  | zero => simp at hi
  | succ p ih =>
    simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    by_cases lt : i < ((List.range p).flatMap b).length
    · rw [List.getElem_append_left lt]
      exact ih lt
    · rw [List.getElem_append_right (by omega)]
      have bound : p*k ≤ i := by rw [packed_length b size] at lt; omega
      have ub : i < (p+1)*k := by simpa only [packed_length b size] using hi
      have div : i/k=p := (Nat.div_eq_iff hk).mpr ⟨bound,by rw [Nat.succ_mul] at ub; omega⟩
      have off : i%k=i-p*k := by have h := Nat.mod_add_div i k; rw [div,Nat.mul_comm k p] at h; omega
      simp only [div,off,packed_length b size]
end SurfaceCanonicalSpelling
end

section

namespace SurfaceCanonicalSpelling
open SurfaceBoundarySuffix

def handles (i : ℕ) : List (ℕ × Bool) := [(2*i,false),(2*i+1,false),(2*i,true),(2*i+1,true)]
def caps (i : ℕ) : List (ℕ × Bool) := [(i,false),(i,false)]
def holes (offset i : ℕ) : List (ℕ × Bool) :=
  let c := offset+2*i
  [(c,false),(c+1,false),(c,true)]

private theorem handle_at (p i : ℕ) (hi : i < ((List.range p).flatMap handles).length) :
    ((List.range p).flatMap handles)[i] = (2*(i/4)+i%2, decide (2 ≤ i%4)) := by
  rw [packed_get handles (k:=4) (fun _ => rfl) (by decide)]
  have lt := Nat.mod_lt i (by decide : 0<4)
  have hh : i%2 = (i%4)%2 := by omega
  rw [hh]
  have cases : i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3 := by omega
  rcases cases with h|h|h|h <;> simp [handles,h]

private theorem cap_at (p i : ℕ) (hi : i < ((List.range p).flatMap caps).length) :
    ((List.range p).flatMap caps)[i] = (i/2,false) := by
  rw [packed_get caps (k:=2) (fun _ => rfl) (by decide)]
  have lt := Nat.mod_lt i (by decide : 0<2)
  have cases : i%2=0 ∨ i%2=1 := by omega
  rcases cases with h|h <;> simp [caps,h]

private theorem hole_at (k n i : ℕ) (hi : i < ((List.range n).flatMap (holes k)).length) :
    ((List.range n).flatMap (holes k))[i] =
      (k+2*(i/3)+(if i%3=1 then 1 else 0), decide (i%3=2)) := by
  rw [packed_get (holes k) (k:=3) (fun _ => rfl) (by decide)]
  have lt := Nat.mod_lt i (by decide : 0<3)
  have cases : i%3=0 ∨ i%3=1 ∨ i%3=2 := by omega
  rcases cases with h|h|h <;> simp [holes,h]


def orient (p n : ℕ) := (List.range p).flatMap handles ++ (List.range n).flatMap (holes (2*p))
def nonorient (p n : ℕ) := (List.range p).flatMap caps ++ (List.range n).flatMap (holes p)

private theorem suffix_rule (core : List (ℕ × Bool)) (k n : ℕ)
    (bound : ∀ i : Fin core.length, (core.get i).1 < k) :
    suffixSpelling (core ++ (List.range n).flatMap (holes k)) core.length n := by
  let tail := (List.range n).flatMap (holes k)
  have lenTail : tail.length = n*3 := packed_length (holes k) (fun _ => rfl) n
  refine ⟨by simp only [List.length_append,packed_length (holes k) (k:=3) (fun _ => rfl), Nat.mul_comm n 3],?_⟩
  intro i j hne hi
  have ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
  simp only [List.get_eq_getElem,List.getElem_append_right hi,hole_at,Prod.fst,Prod.snd]
  by_cases hj : core.length ≤ j.val
  · simp only [List.getElem_append_right hj,hole_at,Prod.fst,Prod.snd,hj,true_and]
    have diff : i.val-core.length ≠ j.val-core.length := by omega
    constructor
    · split_ifs <;> omega
    · intro he hs
      have same := decide_eq_decide.mp hs
      split_ifs at he <;> omega
  · have hj' : j.val < core.length := by omega
    have bnd := bound ⟨j.val,hj'⟩
    change core[j.val].1 < k at bnd
    simp only [List.getElem_append_left hj',hj,false_and]
    have no : k+2*((i.val-core.length)/3)+(if (i.val-core.length)%3=1 then 1 else 0) ≠ core[j.val].1 := by split_ifs <;> omega
    simp [no]

theorem orient_certs (p n : ℕ) :
    suffixSpelling (orient p n) (4*p) n ∧ handlePrefix (orient p n) p := by
  let core := (List.range p).flatMap handles
  have len : core.length = 4*p := by
    rw [Nat.mul_comm]; exact packed_length handles (fun _ => rfl) p
  constructor
  · rw [← len]
    apply suffix_rule
    intro i
    simp only [List.get_eq_getElem,handle_at]
    have := i.isLt
    change i.val < core.length at this
    omega
  · intro i j hi hj ne
    have hne : i.val ≠ j.val := fun h => ne (Fin.ext h)
    have ai : i.val < core.length := hi.trans_le len.ge
    have aj : j.val < core.length := hj.trans_le len.ge
    have token (l : Fin (orient p n).length) (lt : l.val<core.length) :
        (orient p n).get l = (2*(l.val/4)+l.val%2,decide (2 ≤ l.val%4)) := by
      change (core ++ (List.range n).flatMap (holes (2*p)))[l.val] = _
      rw [List.getElem_append_left lt]
      exact handle_at p l.val lt
    rw [token i ai,token j aj]
    dsimp only [Prod.fst,Prod.snd]
    constructor
    · omega
    · intro he hs
      have equiv := decide_eq_decide.mp hs
      omega

theorem nonorient_certs (p n : ℕ) :
    suffixSpelling (nonorient p n) (2*p) n ∧ crosscapPrefix (nonorient p n) p := by
  let core := (List.range p).flatMap caps
  have len : core.length = 2*p := by
    rw [Nat.mul_comm]; exact packed_length caps (fun _ => rfl) p
  constructor
  · rw [← len]
    apply suffix_rule
    intro i
    simp only [List.get_eq_getElem,cap_at]
    have := i.isLt
    change i.val < core.length at this
    omega
  · intro i j hi hj ne
    have ai : i.val < core.length := hi.trans_le len.ge
    have aj : j.val < core.length := hj.trans_le len.ge
    have token (l : Fin (nonorient p n).length) (lt : l.val<core.length) :
        (nonorient p n).get l = (l.val/2,false) := by
      change (core ++ (List.range n).flatMap (holes p))[l.val] = _
      rw [List.getElem_append_left lt]
      exact cap_at p l.val lt
    rw [token i ai,token j aj]
    dsimp only [Prod.fst,Prod.snd]
    tauto
end SurfaceCanonicalSpelling
end

section
open Set SurfaceWordAlphabet
namespace PoincareFiniteWord
abbrev Disk := Metric.closedBall (0:ℂ) 1
noncomputable def point (t : ℝ) : Disk := ⟨Real.fourierChar t,(Real.fourierChar t).2.le⟩
def Family := Σ n : ℕ, List (List (Fin n × Bool))
abbrev surface (X : Family) := Quot (fun u v : Fin X.2.length × Disk =>
    ∃ (i : Fin (X.2.get u.1).length) (j : Fin (X.2.get v.1).length),
      (u.1 ≠ v.1 ∨ i.val ≠ j.val) ∧ ((X.2.get u.1).get i).1 = ((X.2.get v.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, u.2 = point ((i+t)/(X.2.get u.1).length) ∧
        v.2 = point ((j + if ((X.2.get u.1).get i).2 = ((X.2.get v.1).get j).2 then (t:ℝ) else 1-t)/(X.2.get v.1).length))

noncomputable def single {n : ℕ} (w : List (Fin n × Bool)) : surface ⟨n,[w]⟩ ≃ₜ Quot (pairing w point) := by
  letI : Subsingleton (Fin [w].length) := inferInstanceAs (Subsingleton (Fin 1))
  let D := Metric.closedBall (0:ℂ) 1
  let h : Fin [w].length × D ≃ₜ D := {
    toFun := Prod.snd
    invFun := fun x => (0,x)
    left_inv := fun x => Prod.ext (Subsingleton.elim _ _) rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_snd
    continuous_invFun := continuous_const.prodMk continuous_id }
  refine Homeomorph.Quot.congr h ?_
  rintro ⟨i,x⟩ ⟨j,y⟩
  have hi : i=0 := Subsingleton.elim _ _
  have hj : j=0 := Subsingleton.elim _ _
  subst i j
  constructor
  · rintro ⟨i,j,hd,hn,t,hx,hy⟩
    exact ⟨i,j,fun eq => hd.elim (fun f => f rfl) (fun f => f (congrArg Fin.val eq)),hn,t,hx,hy⟩
  · rintro ⟨i,j,hd,hn,t,hx,hy⟩
    exact ⟨i,j,Or.inr (fun eq => hd (Fin.ext eq)),hn,t,hx,hy⟩


end PoincareFiniteWord
open PoincareFiniteWord

end

section
open SurfaceBoundarySuffix SurfaceWordAlphabet
namespace CanonicalEndpoints

private theorem symmetrize_core {D : Type} [TopologicalSpace D] (c h : D → D → Prop) :
    Nonempty (Quot (fun x y => (c x y ∨ c y x) ∨ h x y) ≃ₜ Quot (fun x y => c x y ∨ h x y)) := by
  let r x y := (c x y ∨ c y x) ∨ h x y
  let s x y := c x y ∨ h x y
  have f x y (v : r x y) : Quot.mk s x = Quot.mk s y := by
    rcases v with (v|v)|v
    · exact Quot.sound (Or.inl v : s x y)
    · exact Eq.symm (Quot.sound (Or.inl v : s y x))
    · exact Quot.sound (Or.inr v : s x y)
  have g x y (v : s x y) : Quot.mk r x = Quot.mk r y := by
    rcases v with v|v
    · exact Quot.sound (Or.inl (Or.inl v) : r x y)
    · exact Quot.sound (Or.inr v : r x y)
  exact ⟨{
    toFun := Quot.lift (Quot.mk s) f
    invFun := Quot.lift (Quot.mk r) g
    left_inv := fun u => Quot.inductionOn u (fun _ => rfl)
    right_inv := fun u => Quot.inductionOn u (fun _ => rfl)
    continuous_toFun := continuous_quot_lift _ continuous_quot_mk
    continuous_invFun := continuous_quot_lift _ continuous_quot_mk }⟩

open PoincareFiniteWord
private theorem periodic (u : ℝ) : point (u+1) = point u := by
  apply Subtype.ext
  simp [point,AddChar.map_add_eq_mul,Real.fourierChar_apply',Circle.exp_two_pi]

private theorem core_home (w : List (ℕ × Bool)) (c n : ℕ)
    (cert : suffixSpelling w c n) (k : Disk → Disk → Prop)
    (rule : ∀ x y, front point w c x y ↔ k x y ∨ k y x) :
    Nonempty (Quot (pairing w point) ≃ₜ Quot (fun x y => k x y ∨ negative point c n x y)) := by
  obtain ⟨f⟩ := recognize_suffix point periodic w c n cert
  obtain ⟨g⟩ := symmetrize_core k (negative point c n)
  exact ⟨(f.trans (Homeomorph.Quot.congrRight (fun x y => or_congr (rule x y) Iff.rfl))).trans g⟩

theorem orient_home (p n : ℕ) :
    Nonempty (Quot (pairing (SurfaceCanonicalSpelling.orient p n) point) ≃ₜ
      Quot (fun x y => handles point p n x y ∨ negative point (4*p) n x y)) := by
  obtain ⟨suffix,head⟩ := SurfaceCanonicalSpelling.orient_certs p n
  exact core_home _ _ _ suffix _ (handle_front point p n _ suffix.1 head)

theorem nonorient_home (p n : ℕ) :
    Nonempty (Quot (pairing (SurfaceCanonicalSpelling.nonorient p n) point) ≃ₜ
      Quot (fun x y => crosscaps point p n x y ∨ negative point (2*p) n x y)) := by
  obtain ⟨suffix,head⟩ := SurfaceCanonicalSpelling.nonorient_certs p n
  exact core_home _ _ _ suffix _ (crosscap_front point p n _ suffix.1 head)
end CanonicalEndpoints
end

section
open Set PoincareFiniteWord SurfaceWordAlphabet SurfaceBoundarySuffix
namespace CanonicalEndpoints

private theorem drawn (X : PoincareFiniteWord.Family) (w : List (ℕ × Bool)) (f : Fin X.1 ↪ ℕ)
    (h : X.2.map (List.map (fun s => (f s.1,s.2))) = [w]) :
    Nonempty (PoincareFiniteWord.surface X ≃ₜ Quot (pairing w point)) := by
  obtain ⟨n,ws⟩ := X
  cases ws with
  | nil => contradiction
  | cons u us =>
    have hw : u.map (fun s => (f s.1,s.2)) = w := (List.cons.inj h).1
    have hn := (List.cons.inj h).2
    have hu : us = [] := List.map_eq_nil_iff.mp hn
    subst us
    subst w
    exact ⟨(single u).trans (Homeomorph.Quot.congrRight (fun x y => (pairing_rename f u _ x y).symm))⟩

def target : Prop :=
  let F := Σ n : ℕ, List (List (Fin n × Bool))
  let bigon : F := ⟨1,[[(0,false)],[(0,true)]]⟩
  let canon (X : F) (o : Bool) (p n : ℕ) := ∃ f : Fin X.1 ↪ ℕ,
    X.2.map (List.map (fun s => (f s.1,s.2))) = [
      (List.range p).flatMap (fun i => if o then [(2*i,false),(2*i+1,false),(2*i,true),(2*i+1,true)] else [(i,false),(i,false)]) ++
      (List.range n).flatMap (fun i => let c := (if o then 2*p else p)+2*i; [(c,false),(c+1,false),(c,true)])]
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let S (X : F) := Quot (fun u v : Fin X.2.length × D =>
    ∃ (i : Fin (X.2.get u.1).length) (j : Fin (X.2.get v.1).length),
      (u.1 ≠ v.1 ∨ i.val ≠ j.val) ∧ ((X.2.get u.1).get i).1 = ((X.2.get v.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, u.2 = z ((i+t)/(X.2.get u.1).length) ∧
        v.2 = z ((j + if ((X.2.get u.1).get i).2 = ((X.2.get v.1).get j).2 then (t:ℝ) else 1-t)/(X.2.get v.1).length))
  let R (o : Bool) (p n : ℕ) (u v : D) :=
    let d : ℝ := (if o then 4 else 2) * p + 3 * n
    let edge (s t : ℝ) := u = z (s / d) ∧ v = z (t / d)
    (∃ (i : Fin p) (x : Icc (0 : ℝ) 1), if o then
        edge (4 * i + x) (4 * i + 3 - x) ∨ edge (4 * i + 1 + x) (4 * i + 4 - x)
      else edge (2 * i + x) (2 * i + 1 + x)) ∨
      ∃ (i : Fin n) (x : Icc (0 : ℝ) 1), edge (-(3 * i + x)) (-(3 * i + 3 - x))
  Nonempty (S bigon ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    ∀ (X : F) (o : Bool) (p n : ℕ), (1 ≤ p ∨ o=true ∧ 1 ≤ n) → canon X o p n → Nonempty (S X ≃ₜ Quot (R o p n))


theorem endpoint : target := by
  constructor
  · exact two_monogons
  · intro X o p n _ h
    obtain ⟨f,h⟩ := h
    cases o with
    | true =>
      obtain ⟨e⟩ := drawn X (SurfaceCanonicalSpelling.orient p n) f h
      obtain ⟨g⟩ := orient_home p n
      refine ⟨(e.trans g).trans (Homeomorph.Quot.congrRight ?_)⟩
      intro u v
      simp [handles,negative,point]
    | false =>
      obtain ⟨e⟩ := drawn X (SurfaceCanonicalSpelling.nonorient p n) f h
      obtain ⟨g⟩ := nonorient_home p n
      refine ⟨(e.trans g).trans (Homeomorph.Quot.congrRight ?_)⟩
      intro u v
      simp [crosscaps,negative,point]
end CanonicalEndpoints
end


theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R2.H3 := CanonicalEndpoints.endpoint
