import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
# Realize an elementary transformation of signed face words
Adapted from mccorvie/classification-of-surfaces at e3c7230fe78d7b056a415d9ecae6f77887046b32.
Copyright (c) 2026 ClassificationOfSurfaces contributors. Licensed under Apache-2.0.
-/

/- ClassificationOfSurfaces.CellComplex -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace SurfaceCellComplex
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
end SignedDart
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
@[simp]
theorem homeomorph_same_apply (t : unitInterval) : homeomorph same t = t :=
  rfl
theorem homeomorph_opposite_apply (t : unitInterval) :
    homeomorph opposite t = unitInterval.symm t :=
  rfl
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
theorem continuous_mk {Face : Type u} {sideCount : Face → ℕ}
    (identifications : Set (Identification Face sideCount)) :
    Continuous (mk identifications) :=
  continuous_quotient_mk'
theorem mk_source_eq_mk_target {Face : Type u} {sideCount : Face → ℕ}
    {identifications : Set (Identification Face sideCount)}
    (identification : Identification Face sideCount) (h : identification ∈ identifications)
    (t : unitInterval) :
    mk identifications (identification.source.point t) =
      mk identifications (identification.target.point (identification.parameter t)) :=
  Quotient.sound (related_of_mem identification h t)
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
end PolygonCell
namespace PolygonGluing
end PolygonGluing
namespace SurfaceCellComplex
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
@[simp]
theorem edgeOfDart_flip {α : Type*} (d : SignedDart α) :
    edgeOfDart d.flip = edgeOfDart d := by
  cases d <;> rfl
def inverseWord {α : Type*} (word : List (SignedDart α)) :
    List (SignedDart α) :=
  word.reverse.map SignedDart.flip
@[simp]
theorem inverseWord_length {α : Type*} (word : List (SignedDart α)) :
    (inverseWord word).length = word.length := by
  simp [inverseWord]
@[simp]
theorem inverseWord_inverseWord {α : Type*} (word : List (SignedDart α)) :
    inverseWord (inverseWord word) = word := by
  simp [inverseWord, List.map_map, Function.comp_def]
@[simp]
theorem inverseWord_append {α : Type*}
    (left right : List (SignedDart α)) :
    inverseWord (left ++ right) = inverseWord right ++ inverseWord left := by
  simp [inverseWord]
theorem inverseWord_isRotated {α : Type*}
    {left right : List (SignedDart α)} (h : left.IsRotated right) :
    (inverseWord left).IsRotated (inverseWord right) := by
  exact h.reverse.map SignedDart.flip
@[simp]
theorem map_edgeOfDart_inverseWord {α : Type*}
    (word : List (SignedDart α)) :
    (inverseWord word).map edgeOfDart = (word.map edgeOfDart).reverse := by
  simp [inverseWord, List.map_map, Function.comp_def]
structure EdgeRelabeling (α β : Type*) where
  edgeEquiv : α ≃ β
  reverse : α → Bool
namespace EdgeRelabeling
def mapDart {α β : Type*} (e : EdgeRelabeling α β) : SignedDart α → SignedDart β
  | .pos a =>
      if e.reverse a then
        .neg (e.edgeEquiv a)
      else
        .pos (e.edgeEquiv a)
  | .neg a =>
      if e.reverse a then
        .pos (e.edgeEquiv a)
      else
        .neg (e.edgeEquiv a)
def refl (α : Type*) : EdgeRelabeling α α where
  edgeEquiv := Equiv.refl α
  reverse := fun _ ↦ false
def symm {α β : Type*} (e : EdgeRelabeling α β) : EdgeRelabeling β α where
  edgeEquiv := e.edgeEquiv.symm
  reverse := fun b ↦ e.reverse (e.edgeEquiv.symm b)
@[simp]
theorem mapDart_refl {α : Type*} (d : SignedDart α) :
    (refl α).mapDart d = d := by
  cases d <;> rfl
@[simp]
theorem mapDart_symm_apply {α β : Type*} (e : EdgeRelabeling α β)
    (d : SignedDart α) :
    e.symm.mapDart (e.mapDart d) = d := by
  cases d with
  | pos a =>
      cases h : e.reverse a <;>
        simp [mapDart, symm, h]
  | neg a =>
      cases h : e.reverse a <;>
        simp [mapDart, symm, h]
@[simp]
theorem mapDart_apply_symm {α β : Type*} (e : EdgeRelabeling α β)
    (d : SignedDart β) :
    e.mapDart (e.symm.mapDart d) = d := by
  cases d with
  | pos b =>
      cases h : e.reverse (e.edgeEquiv.symm b) <;>
        simp [mapDart, symm, h]
  | neg b =>
      cases h : e.reverse (e.edgeEquiv.symm b) <;>
        simp [mapDart, symm, h]
def dartEquiv {α β : Type*} (e : EdgeRelabeling α β) :
    SignedDart α ≃ SignedDart β where
  toFun := e.mapDart
  invFun := e.symm.mapDart
  left_inv := e.mapDart_symm_apply
  right_inv := e.mapDart_apply_symm
@[simp]
theorem dartEquiv_apply {α β : Type*} (e : EdgeRelabeling α β) (d : SignedDart α) :
    e.dartEquiv d = e.mapDart d :=
  rfl
@[simp]
theorem edgeOfDart_mapDart {α β : Type*} (e : EdgeRelabeling α β)
    (d : SignedDart α) :
    edgeOfDart (e.mapDart d) = e.edgeEquiv (edgeOfDart d) := by
  cases d with
  | pos a =>
      cases h : e.reverse a <;>
        simp [mapDart, h, edgeOfDart]
  | neg a =>
      cases h : e.reverse a <;>
        simp [mapDart, h, edgeOfDart]
@[simp]
theorem mapDart_flip {α β : Type*} (e : EdgeRelabeling α β)
    (d : SignedDart α) :
    e.mapDart d.flip = (e.mapDart d).flip := by
  cases d with
  | pos a =>
      cases h : e.reverse a <;>
        simp [mapDart, SignedDart.flip, h]
  | neg a =>
      cases h : e.reverse a <;>
        simp [mapDart, SignedDart.flip, h]
theorem map_mapDart_refl {α : Type*} (l : List (SignedDart α)) :
    l.map (refl α).mapDart = l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
      simp only [List.map_cons, mapDart_refl, ih]
theorem map_mapDart_symm {α β : Type*}
    (e : EdgeRelabeling α β) (l : List (SignedDart α)) :
    (l.map e.mapDart).map e.symm.mapDart = l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
      simp only [List.map_cons, mapDart_symm_apply, ih]
end EdgeRelabeling
structure OrientedFace (P : FiniteCyclicPresentation) where
  face : P.Face
  orientation : Bool
deriving DecidableEq, Fintype
namespace OrientedFace
def pos {P : FiniteCyclicPresentation} (f : P.Face) : P.OrientedFace :=
  ⟨f, false⟩
def neg {P : FiniteCyclicPresentation} (f : P.Face) : P.OrientedFace :=
  ⟨f, true⟩
def flip {P : FiniteCyclicPresentation} (f : P.OrientedFace) :
    P.OrientedFace :=
  ⟨f.face, !f.orientation⟩
@[simp]
theorem flip_face {P : FiniteCyclicPresentation} (f : P.OrientedFace) :
    f.flip.face = f.face :=
  rfl
@[simp]
theorem flip_flip {P : FiniteCyclicPresentation} (f : P.OrientedFace) :
    f.flip.flip = f := by
  cases f with
  | mk face orientation =>
      cases orientation <;> rfl
end OrientedFace
def orientedBoundary (P : FiniteCyclicPresentation)
    (f : P.OrientedFace) : List P.Dart :=
  if f.orientation then inverseWord (P.boundary f.face) else P.boundary f.face
@[simp]
theorem orientedBoundary_pos (P : FiniteCyclicPresentation) (f : P.Face) :
    P.orientedBoundary (.pos f) = P.boundary f :=
  rfl
@[simp]
theorem orientedBoundary_neg (P : FiniteCyclicPresentation) (f : P.Face) :
    P.orientedBoundary (.neg f) = inverseWord (P.boundary f) :=
  rfl
@[simp]
theorem orientedBoundary_flip (P : FiniteCyclicPresentation)
    (f : P.OrientedFace) :
    P.orientedBoundary f.flip = inverseWord (P.orientedBoundary f) := by
  cases f with
  | mk face orientation =>
      cases orientation <;> simp [OrientedFace.flip, orientedBoundary]
@[simp]
theorem orientedBoundary_length (P : FiniteCyclicPresentation)
    (f : P.OrientedFace) :
    (P.orientedBoundary f).length = (P.boundary f.face).length := by
  cases f with
  | mk face orientation =>
      cases orientation <;> simp [orientedBoundary]
def faceEdgeMultiplicity (P : FiniteCyclicPresentation) (f : P.Face) (e : P.Edge) : ℕ :=
  ((P.boundary f).map edgeOfDart).count e
theorem orientedBoundary_edgeMultiplicity (P : FiniteCyclicPresentation)
    (f : P.OrientedFace) (e : P.Edge) :
    ((P.orientedBoundary f).map edgeOfDart).count e =
      P.faceEdgeMultiplicity f.face e := by
  cases f with
  | mk face orientation =>
      cases orientation
      · rfl
      · unfold faceEdgeMultiplicity
        rw [orientedBoundary, if_pos rfl, map_edgeOfDart_inverseWord]
        exact (List.reverse_perm _).count_eq e
def edgeMultiplicity (P : FiniteCyclicPresentation) (e : P.Edge) : ℕ :=
  ∑ f : P.Face, P.faceEdgeMultiplicity f e
def IsBoundaryEdge (P : FiniteCyclicPresentation) (e : P.Edge) : Prop :=
  P.edgeMultiplicity e = 1
def IsSurfaceValid (P : FiniteCyclicPresentation) : Prop :=
  Nonempty P.Face ∧
    (∀ f, P.boundary f ≠ []) ∧
    (∀ f g, (P.boundary f).IsRotated (P.boundary g) → f = g) ∧
    ∀ e, P.edgeMultiplicity e = 1 ∨ P.edgeMultiplicity e = 2
def FaceAdjacent (P : FiniteCyclicPresentation) (f g : P.Face) : Prop :=
  ∃ e : P.Edge,
    e ∈ (P.boundary f).map edgeOfDart ∧ e ∈ (P.boundary g).map edgeOfDart
def IsConnected (P : FiniteCyclicPresentation) : Prop :=
  Nonempty P.Face ∧ ∀ f g, Relation.ReflTransGen P.FaceAdjacent f g
abbrev emptyWordSphere : FiniteCyclicPresentation where
  edgeCount := 0
  faces := [[]]
theorem emptyWordSphere_boundary (f : emptyWordSphere.Face) :
    emptyWordSphere.boundary f = [] := by
  simp [boundary, emptyWordSphere]
theorem emptyWordSphere_not_isSurfaceValid :
    ¬ emptyWordSphere.IsSurfaceValid := by
  intro h
  let f : emptyWordSphere.Face := ⟨0, by simp [emptyWordSphere]⟩
  exact h.2.1 f (emptyWordSphere_boundary f)
namespace PresentationIso
end PresentationIso
structure SignedPresentationIso (P Q : FiniteCyclicPresentation) where
  edgeRelabeling : EdgeRelabeling P.Edge Q.Edge
  faceEquiv : P.Face ≃ Q.Face
  boundary_rotated :
    ∀ f, ((P.boundary f).map edgeRelabeling.mapDart).IsRotated
      (Q.boundary (faceEquiv f))
namespace SignedPresentationIso
abbrev edgeEquiv {P Q : FiniteCyclicPresentation} (e : SignedPresentationIso P Q) :
    P.Edge ≃ Q.Edge :=
  e.edgeRelabeling.edgeEquiv
def refl (P : FiniteCyclicPresentation) : SignedPresentationIso P P where
  edgeRelabeling := EdgeRelabeling.refl P.Edge
  faceEquiv := Equiv.refl P.Face
  boundary_rotated := by
    intro f
    rw [EdgeRelabeling.map_mapDart_refl]
    exact List.IsRotated.refl (P.boundary f)
def symm {P Q : FiniteCyclicPresentation} (e : SignedPresentationIso P Q) :
    SignedPresentationIso Q P where
  edgeRelabeling := e.edgeRelabeling.symm
  faceEquiv := e.faceEquiv.symm
  boundary_rotated := by
    intro f
    have h := (e.boundary_rotated (e.faceEquiv.symm f)).symm.map
      e.edgeRelabeling.symm.mapDart
    rw [EdgeRelabeling.map_mapDart_symm] at h
    simpa only [e.faceEquiv.apply_symm_apply] using h
theorem faceEdgeMultiplicity_eq {P Q : FiniteCyclicPresentation}
    (e : SignedPresentationIso P Q) (f : P.Face) (a : P.Edge) :
    P.faceEdgeMultiplicity f a =
      Q.faceEdgeMultiplicity (e.faceEquiv f) (e.edgeEquiv a) := by
  have h := (e.boundary_rotated f).map edgeOfDart
  have hcount := h.perm.count_eq (e.edgeEquiv a)
  have hcount' :
      (((P.boundary f).map edgeOfDart).map e.edgeEquiv).count (e.edgeEquiv a) =
        ((Q.boundary (e.faceEquiv f)).map edgeOfDart).count (e.edgeEquiv a) := by
    simpa [List.map_map, Function.comp_def] using hcount
  calc
    P.faceEdgeMultiplicity f a =
        (((P.boundary f).map edgeOfDart).map e.edgeEquiv).count (e.edgeEquiv a) := by
          symm
          exact List.count_map_of_injective _ e.edgeEquiv e.edgeEquiv.injective a
    _ = Q.faceEdgeMultiplicity (e.faceEquiv f) (e.edgeEquiv a) := hcount'
theorem edgeMultiplicity_eq {P Q : FiniteCyclicPresentation}
    (e : SignedPresentationIso P Q) (a : P.Edge) :
    P.edgeMultiplicity a = Q.edgeMultiplicity (e.edgeEquiv a) := by
  unfold edgeMultiplicity
  exact Fintype.sum_equiv e.faceEquiv _ _ fun f ↦ e.faceEdgeMultiplicity_eq f a
theorem boundary_length_eq {P Q : FiniteCyclicPresentation}
    (e : SignedPresentationIso P Q) (f : P.Face) :
    (P.boundary f).length = (Q.boundary (e.faceEquiv f)).length := by
  simpa using (e.boundary_rotated f).perm.length_eq
theorem map_isRotated {P Q : FiniteCyclicPresentation}
    (e : SignedPresentationIso P Q) {f g : P.Face}
    (h : (P.boundary f).IsRotated (P.boundary g)) :
    (Q.boundary (e.faceEquiv f)).IsRotated (Q.boundary (e.faceEquiv g)) := by
  exact (e.boundary_rotated f).symm.trans
    ((h.map e.edgeRelabeling.mapDart).trans (e.boundary_rotated g))
theorem isRotated_iff {P Q : FiniteCyclicPresentation}
    (e : SignedPresentationIso P Q) (f g : P.Face) :
    (P.boundary f).IsRotated (P.boundary g) ↔
      (Q.boundary (e.faceEquiv f)).IsRotated (Q.boundary (e.faceEquiv g)) := by
  constructor
  · exact e.map_isRotated
  · intro h
    simpa [SignedPresentationIso.symm] using e.symm.map_isRotated h
theorem isBoundaryEdge_iff {P Q : FiniteCyclicPresentation}
    (e : SignedPresentationIso P Q) (a : P.Edge) :
    P.IsBoundaryEdge a ↔ Q.IsBoundaryEdge (e.edgeEquiv a) := by
  unfold IsBoundaryEdge
  rw [e.edgeMultiplicity_eq]
theorem isSurfaceValid {P Q : FiniteCyclicPresentation}
    (e : SignedPresentationIso P Q) (h : P.IsSurfaceValid) : Q.IsSurfaceValid := by
  refine ⟨e.faceEquiv.nonempty_congr.mp h.1, ?_, ?_, ?_⟩
  · intro q hq
    let f := e.faceEquiv.symm q
    have hlength := e.boundary_length_eq f
    rw [e.faceEquiv.apply_symm_apply] at hlength
    have hzero : (P.boundary f).length = 0 := by
      simpa only [hq, List.length_nil] using hlength
    exact h.2.1 f (List.length_eq_zero_iff.mp hzero)
  · intro q r hqr
    let f := e.faceEquiv.symm q
    let g := e.faceEquiv.symm r
    have htarget :
        (Q.boundary (e.faceEquiv f)).IsRotated (Q.boundary (e.faceEquiv g)) := by
      dsimp [f, g]
      simpa only [e.faceEquiv.apply_symm_apply] using hqr
    have hsource := (e.isRotated_iff f g).mpr htarget
    exact e.faceEquiv.symm.injective (h.2.2.1 f g hsource)
  · intro b
    let a := e.edgeEquiv.symm b
    have hmultiplicity := h.2.2.2 a
    rw [e.edgeMultiplicity_eq] at hmultiplicity
    dsimp [a] at hmultiplicity
    simpa only [e.edgeEquiv.apply_symm_apply] using hmultiplicity
end SignedPresentationIso
def IsEmptyWordSphere (P : FiniteCyclicPresentation) : Prop :=
  Nonempty (SignedPresentationIso emptyWordSphere P)
theorem IsEmptyWordSphere.not_isSurfaceValid
    {P : FiniteCyclicPresentation} (h : P.IsEmptyWordSphere) :
    ¬ P.IsSurfaceValid := by
  intro hvalid
  rcases h with ⟨e⟩
  exact emptyWordSphere_not_isSurfaceValid (e.symm.isSurfaceValid hvalid)
namespace SignedPresentationIso
end SignedPresentationIso
end FiniteCyclicPresentation
end ClassificationOfSurfaces
end Topology
end LeanEval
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
@[simp]
theorem identification_direction {P : FiniteCyclicPresentation} (pairing : P.BoundaryPairing) :
    pairing.identification.direction = pairing.direction :=
  rfl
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
def PolygonallyEquivalent
    (P Q : FiniteCyclicPresentation) (validP : P.IsSurfaceValid)
    (validQ : Q.IsSurfaceValid) : Prop :=
  Nonempty (P.PolygonalRealization validP ≃ₜ Q.PolygonalRealization validQ)
end FiniteCyclicPresentation
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.FiniteCyclicSignedRealization -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
open Complex
namespace PolygonCell
noncomputable def rotationUnit (n k : ℕ) : Circle :=
  Circle.exp (2 * Real.pi * k / n)
noncomputable def rotateHomeomorph {n m : ℕ} (h : n = m) (k : ℕ) :
    PolygonCell n ≃ₜ PolygonCell m := by
  subst m
  exact
    { toFun := fun z => ⟨(rotationUnit n k : ℂ) * z.val, by
        rw [Metric.mem_closedBall, Complex.dist_eq, sub_zero, norm_mul,
          Circle.norm_coe, one_mul]
        simpa only [Metric.mem_closedBall, Complex.dist_eq, sub_zero] using z.property⟩
      invFun := fun z => ⟨((rotationUnit n k)⁻¹ : Circle) * z.val, by
        rw [Metric.mem_closedBall, Complex.dist_eq, sub_zero, norm_mul,
          Circle.norm_coe, one_mul]
        simpa only [Metric.mem_closedBall, Complex.dist_eq, sub_zero] using z.property⟩
      left_inv := by
        intro z
        apply PolygonCell.ext
        dsimp
        rw [← mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero (rotationUnit n k)), one_mul]
      right_inv := by
        intro z
        apply PolygonCell.ext
        dsimp
        rw [← mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero (rotationUnit n k)), one_mul]
      continuous_toFun := by
        apply continuous_induced_rng.2
        fun_prop
      continuous_invFun := by
        apply continuous_induced_rng.2
        fun_prop }
def rotateIndex {n : ℕ} (hn : 0 < n) (k : ℕ) (i : Fin n) : Fin n :=
  ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩
@[simp]
theorem rotateIndex_val {n : ℕ} (hn : 0 < n) (k : ℕ) (i : Fin n) :
    (rotateIndex hn k i).val = (i.val + k) % n :=
  rfl
theorem rotateHomeomorph_side {n : ℕ} (hn : 0 < n) (k : ℕ)
    (i : Fin n) (t : unitInterval) :
    rotateHomeomorph (Eq.refl n) k (side i t) =
      side (rotateIndex hn k i) t := by
  apply PolygonCell.ext
  change ((Circle.exp (2 * Real.pi * k / n) : Circle) : ℂ) *
      ((Circle.exp (sideAngle i t) : Circle) : ℂ) =
    ((Circle.exp (sideAngle (rotateIndex hn k i) t) : Circle) : ℂ)
  rw [← Circle.coe_mul, ← Circle.exp_add]
  apply congrArg (fun z : Circle => (z : ℂ))
  apply Circle.exp_eq_exp.mpr
  refine ⟨Int.ofNat ((i.val + k) / n), ?_⟩
  simp only [sideAngle, rotateIndex_val]
  have hdecomp : (i.val + k) % n + n * ((i.val + k) / n) = i.val + k :=
    Nat.mod_add_div (i.val + k) n
  have hdecompR := congrArg (fun q : ℕ => (q : ℝ)) hdecomp
  push_cast at hdecompR
  have hquot :
      ((Int.ofNat ((i.val + k) / n) : ℤ) : ℝ) =
        (((i.val + k) / n : ℕ) : ℝ) := by
    rfl
  rw [hquot]
  field_simp [hn.ne']
  nlinarith [hdecompR]
theorem rotateHomeomorph_side_of_eq {n m : ℕ} (h : n = m) (hm : 0 < m) (k : ℕ)
    (i : Fin n) (t : unitInterval) :
    rotateHomeomorph h k (side i t) =
      side
        (⟨(i.val + k) % m, Nat.mod_lt _ hm⟩ : Fin m) t := by
  subst m
  exact rotateHomeomorph_side hm k i t
end PolygonCell
namespace FiniteCyclicPresentation.SignedPresentationIso
open SurfaceCellComplex
variable {P Q : FiniteCyclicPresentation}
noncomputable def faceRotation (e : SignedPresentationIso P Q) (f : P.Face) : ℕ :=
  Classical.choose (e.boundary_rotated f).symm
noncomputable def faceHomeomorph (e : SignedPresentationIso P Q) (f : P.Face) :
    PolygonCell (P.boundary f).length ≃ₜ
      PolygonCell (Q.boundary (e.faceEquiv f)).length :=
  PolygonCell.rotateHomeomorph (e.boundary_length_eq f) (e.faceRotation f)
noncomputable def preHomeomorph (e : SignedPresentationIso P Q) :
    P.PolygonalPreRealization ≃ₜ Q.PolygonalPreRealization :=
  (IsHomeomorph.sigmaMap e.faceEquiv.bijective
      (fun f => (e.faceHomeomorph f).isHomeomorph)).homeomorph
    (Sigma.map e.faceEquiv fun f => e.faceHomeomorph f)
end FiniteCyclicPresentation.SignedPresentationIso
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ClassificationOfSurfaces.FiniteCyclicUnorientedRealization -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
open Complex
open scoped ComplexConjugate
namespace PolygonCell
noncomputable def reflectionHomeomorph (n : ℕ) : PolygonCell n ≃ₜ PolygonCell n where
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
theorem reflectionHomeomorph_side {n : ℕ} (i : Fin n) (t : unitInterval) :
    reflectionHomeomorph n (side i t) =
      side i.rev (unitInterval.symm t) := by
  apply PolygonCell.ext
  change conj (Circle.exp (sideAngle i t) : ℂ) =
    (Circle.exp (sideAngle i.rev (unitInterval.symm t)) : Circle)
  rw [← Circle.coe_inv_eq_conj, ← Circle.exp_neg]
  apply congrArg (fun z : Circle ↦ (z : ℂ))
  apply Circle.exp_eq_exp.mpr
  refine ⟨-1, ?_⟩
  simp only [sideAngle, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
    unitInterval.coe_symm_eq]
  rw [show i.rev.val = n - (i.val + 1) from rfl]
  rw [Nat.cast_sub (Nat.succ_le_iff.mpr i.isLt)]
  push_cast
  field_simp [Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)]
  ring
end PolygonCell
namespace FiniteCyclicPresentation
open SurfaceCellComplex
structure UnorientedPresentationIso (P Q : FiniteCyclicPresentation) where
  edgeRelabeling : EdgeRelabeling P.Edge Q.Edge
  faceEquiv : P.Face ≃ Q.Face
  reverseFace : P.Face → Bool
  boundary_rotated :
    ∀ f, ((P.boundary f).map edgeRelabeling.mapDart).IsRotated
      (Q.orientedBoundary ⟨faceEquiv f, reverseFace f⟩)
namespace UnorientedPresentationIso
variable {P Q : FiniteCyclicPresentation}
abbrev edgeEquiv (e : UnorientedPresentationIso P Q) : P.Edge ≃ Q.Edge :=
  e.edgeRelabeling.edgeEquiv
theorem boundary_length_eq (e : UnorientedPresentationIso P Q) (f : P.Face) :
    (P.boundary f).length = (Q.boundary (e.faceEquiv f)).length := by
  rw [← Q.orientedBoundary_length
    (⟨e.faceEquiv f, e.reverseFace f⟩ : Q.OrientedFace)]
  simpa only [List.length_map] using
    (e.boundary_rotated f).perm.length_eq
theorem faceEdgeMultiplicity_eq (e : UnorientedPresentationIso P Q)
    (f : P.Face) (a : P.Edge) :
    P.faceEdgeMultiplicity f a =
      Q.faceEdgeMultiplicity (e.faceEquiv f) (e.edgeEquiv a) := by
  have h := (e.boundary_rotated f).map edgeOfDart
  have hcount := h.perm.count_eq (e.edgeEquiv a)
  have horiented :=
    Q.orientedBoundary_edgeMultiplicity
      (⟨e.faceEquiv f, e.reverseFace f⟩ : Q.OrientedFace)
      (e.edgeEquiv a)
  have hcount' :
      (((P.boundary f).map edgeOfDart).map e.edgeEquiv).count
          (e.edgeEquiv a) =
        Q.faceEdgeMultiplicity (e.faceEquiv f) (e.edgeEquiv a) := by
    rw [← horiented]
    simpa [List.map_map, Function.comp_def] using hcount
  calc
    P.faceEdgeMultiplicity f a =
        (((P.boundary f).map edgeOfDart).map e.edgeEquiv).count
          (e.edgeEquiv a) := by
      symm
      exact List.count_map_of_injective _ e.edgeEquiv e.edgeEquiv.injective a
    _ = Q.faceEdgeMultiplicity (e.faceEquiv f) (e.edgeEquiv a) := hcount'
theorem edgeMultiplicity_eq (e : UnorientedPresentationIso P Q) (a : P.Edge) :
    P.edgeMultiplicity a = Q.edgeMultiplicity (e.edgeEquiv a) := by
  unfold edgeMultiplicity
  exact Fintype.sum_equiv e.faceEquiv _ _ fun f ↦ e.faceEdgeMultiplicity_eq f a
theorem isBoundaryEdge_iff (e : UnorientedPresentationIso P Q) (a : P.Edge) :
    P.IsBoundaryEdge a ↔ Q.IsBoundaryEdge (e.edgeEquiv a) := by
  unfold IsBoundaryEdge
  rw [e.edgeMultiplicity_eq]
theorem inverseWord_get_rev {α : Type*}
    (word : List (SignedDart α)) (i : Fin word.length) :
    (inverseWord word).get
        ⟨i.val, by simpa only [inverseWord_length] using i.isLt⟩ =
      (word.get i.rev).flip := by
  simp [inverseWord]
  congr 2
  omega
noncomputable def faceRotation (e : UnorientedPresentationIso P Q) (f : P.Face) : ℕ :=
  Classical.choose (e.boundary_rotated f).symm
theorem rotate_target_orientedBoundary
    (e : UnorientedPresentationIso P Q) (f : P.Face) :
    (Q.orientedBoundary ⟨e.faceEquiv f, e.reverseFace f⟩).rotate
        (e.faceRotation f) =
      (P.boundary f).map e.edgeRelabeling.mapDart :=
  Classical.choose_spec (e.boundary_rotated f).symm
noncomputable def orientedSideIndex
    (e : UnorientedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (f : P.Face) (i : Fin (P.boundary f).length) :
    Fin (Q.orientedBoundary ⟨e.faceEquiv f, e.reverseFace f⟩).length := by
  have hpos : 0 <
      (Q.orientedBoundary ⟨e.faceEquiv f, e.reverseFace f⟩).length := by
    rw [Q.orientedBoundary_length]
    exact List.length_pos_of_ne_nil (validQ.2.1 (e.faceEquiv f))
  exact ⟨(i.val + e.faceRotation f) %
    (Q.orientedBoundary ⟨e.faceEquiv f, e.reverseFace f⟩).length,
      Nat.mod_lt _ hpos⟩
noncomputable def sideIndex
    (e : UnorientedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (f : P.Face) (i : Fin (P.boundary f).length) :
    Fin (Q.boundary (e.faceEquiv f)).length :=
  let j := (e.orientedSideIndex validQ f i).cast
    (Q.orientedBoundary_length
      (⟨e.faceEquiv f, e.reverseFace f⟩ : Q.OrientedFace))
  if e.reverseFace f then j.rev else j
def sideParameter (e : UnorientedPresentationIso P Q)
    (f : P.Face) (t : unitInterval) : unitInterval :=
  if e.reverseFace f then unitInterval.symm t else t
@[simp]
theorem sideParameter_sideParameter
    (e : UnorientedPresentationIso P Q) (f : P.Face) (t : unitInterval) :
    e.sideParameter f (e.sideParameter f t) = t := by
  cases h : e.reverseFace f <;>
    simp [sideParameter, h, unitInterval.symm_symm]
theorem orientedBoundary_get_orientedSideIndex
    (e : UnorientedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (f : P.Face) (i : Fin (P.boundary f).length) :
    (Q.orientedBoundary ⟨e.faceEquiv f, e.reverseFace f⟩).get
        (e.orientedSideIndex validQ f i) =
      e.edgeRelabeling.mapDart ((P.boundary f).get i) := by
  let target :=
    Q.orientedBoundary ⟨e.faceEquiv f, e.reverseFace f⟩
  let mapped := (P.boundary f).map e.edgeRelabeling.mapDart
  have hrot : target.rotate (e.faceRotation f) = mapped :=
    e.rotate_target_orientedBoundary f
  have hlen : target.length = mapped.length := by
    rw [← hrot, List.length_rotate]
  have hiTarget : i.val < target.length := by
    rw [hlen]
    simpa only [mapped, List.length_map] using i.isLt
  have hpoint :
      (target.rotate (e.faceRotation f))[i.val]? = mapped[i.val]? :=
    congrArg (fun word => word[i.val]?) hrot
  rw [List.getElem?_rotate hiTarget] at hpoint
  have hmapped :
      mapped[i.val]? =
        some (e.edgeRelabeling.mapDart ((P.boundary f).get i)) := by
    simp [mapped, i.isLt]
  rw [hmapped] at hpoint
  rw [← Option.some_inj, ← hpoint]
  simp [orientedSideIndex, target]
theorem boundary_get_sideIndex
    (e : UnorientedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (f : P.Face) (i : Fin (P.boundary f).length) :
    (Q.boundary (e.faceEquiv f)).get (e.sideIndex validQ f i) =
      if e.reverseFace f then
        (e.edgeRelabeling.mapDart ((P.boundary f).get i)).flip
      else
        e.edgeRelabeling.mapDart ((P.boundary f).get i) := by
  have horiented := e.orientedBoundary_get_orientedSideIndex validQ f i
  cases hreverse : e.reverseFace f
  · let idx := e.orientedSideIndex validQ f i
    have hor : ∀ (u : List Q.Dart) (hu : Q.orientedBoundary ⟨e.faceEquiv f, e.reverseFace f⟩ = u),
        u.get (idx.cast (congrArg List.length hu)) = e.edgeRelabeling.mapDart ((P.boundary f).get i) := by
      intro u hu
      subst u
      exact horiented
    have hu : Q.orientedBoundary ⟨e.faceEquiv f, e.reverseFace f⟩ = Q.boundary (e.faceEquiv f) := by
      simp [orientedBoundary,hreverse]
    simpa only [sideIndex,hreverse,Bool.false_eq_true,if_false] using hor _ hu
  · let target := inverseWord (Q.boundary (e.faceEquiv f))
    let mapped := (P.boundary f).map e.edgeRelabeling.mapDart
    have hrot : target.rotate (e.faceRotation f) = mapped := by
      simpa only [target, mapped, hreverse, orientedBoundary, if_true] using
        e.rotate_target_orientedBoundary f
    have hlen : target.length = mapped.length := by
      rw [← hrot, List.length_rotate]
    have hiTarget : i.val < target.length := by
      rw [hlen]
      simpa only [mapped, List.length_map] using i.isLt
    let jTarget : Fin target.length :=
      ⟨(i.val + e.faceRotation f) % target.length,
        Nat.mod_lt _ (Nat.zero_lt_of_lt hiTarget)⟩
    have hpoint :
        (target.rotate (e.faceRotation f))[i.val]? = mapped[i.val]? :=
      congrArg (fun word => word[i.val]?) hrot
    rw [List.getElem?_rotate hiTarget] at hpoint
    have horiented' :
        target.get jTarget =
          e.edgeRelabeling.mapDart ((P.boundary f).get i) := by
      have htargetSome :
          target[jTarget.val]? = some (target.get jTarget) := by
        simp [jTarget.isLt]
      have hmappedSome :
          mapped[i.val]? =
            some (e.edgeRelabeling.mapDart ((P.boundary f).get i)) := by
        simp [mapped, i.isLt]
      rw [hmappedSome] at hpoint
      exact Option.some.inj (htargetSome.symm.trans hpoint)
    let j : Fin (Q.boundary (e.faceEquiv f)).length :=
      jTarget.cast (by simp only [target, inverseWord_length])
    have hinverse :=
      inverseWord_get_rev (Q.boundary (e.faceEquiv f)) j
    have hindex :
        (⟨j.val, by simpa only [inverseWord_length] using j.isLt⟩ :
            Fin (inverseWord (Q.boundary (e.faceEquiv f))).length) =
          jTarget := by
      apply Fin.ext
      rfl
    rw [hindex] at hinverse
    have hflipped :=
      congrArg SignedDart.flip (hinverse.symm.trans horiented')
    have hside : e.sideIndex validQ f i = j.rev := by
      apply Fin.ext
      simp [sideIndex, orientedSideIndex, hreverse, j, jTarget, target]
    rw [hside]
    simpa using hflipped
noncomputable def faceHomeomorph
    (e : UnorientedPresentationIso P Q) (f : P.Face) :
    PolygonCell (P.boundary f).length ≃ₜ
      PolygonCell (Q.boundary (e.faceEquiv f)).length :=
  let rotation :=
    PolygonCell.rotateHomeomorph (e.boundary_length_eq f) (e.faceRotation f)
  if e.reverseFace f then
    rotation.trans
      (PolygonCell.reflectionHomeomorph
        (Q.boundary (e.faceEquiv f)).length)
  else
    rotation
theorem faceHomeomorph_side
    (e : UnorientedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (f : P.Face) (i : Fin (P.boundary f).length) (t : unitInterval) :
    e.faceHomeomorph f (PolygonCell.side i t) =
      PolygonCell.side (e.sideIndex validQ f i) (e.sideParameter f t) := by
  cases hreverse : e.reverseFace f
  · simp only [faceHomeomorph, hreverse, Bool.false_eq_true, ↓reduceIte,
      sideIndex, sideParameter]
    have hindex :
        (e.orientedSideIndex validQ f i).cast
            (Q.orientedBoundary_length
              (⟨e.faceEquiv f, e.reverseFace f⟩ : Q.OrientedFace)) =
          (⟨(i.val + e.faceRotation f) %
              (Q.boundary (e.faceEquiv f)).length,
            Nat.mod_lt _
              (List.length_pos_of_ne_nil
                (validQ.2.1 (e.faceEquiv f)))⟩ :
            Fin (Q.boundary (e.faceEquiv f)).length) := by
      apply Fin.ext
      simp [orientedSideIndex, hreverse, orientedBoundary] <;> rfl
    rw [hindex]
    exact PolygonCell.rotateHomeomorph_side_of_eq
      (e.boundary_length_eq f)
      (List.length_pos_of_ne_nil (validQ.2.1 (e.faceEquiv f)))
      (e.faceRotation f) i t
  · simp only [faceHomeomorph, hreverse, ↓reduceIte, Homeomorph.trans_apply,
      sideIndex, sideParameter]
    have hindex :
        (e.orientedSideIndex validQ f i).cast
            (Q.orientedBoundary_length
              (⟨e.faceEquiv f, e.reverseFace f⟩ : Q.OrientedFace)) =
          (⟨(i.val + e.faceRotation f) %
              (Q.boundary (e.faceEquiv f)).length,
            Nat.mod_lt _
              (List.length_pos_of_ne_nil
                (validQ.2.1 (e.faceEquiv f)))⟩ :
            Fin (Q.boundary (e.faceEquiv f)).length) := by
      apply Fin.ext
      simp [orientedSideIndex, hreverse, orientedBoundary] <;> rfl
    rw [hindex]
    rw [PolygonCell.rotateHomeomorph_side_of_eq
      (e.boundary_length_eq f)
      (List.length_pos_of_ne_nil (validQ.2.1 (e.faceEquiv f)))
      (e.faceRotation f) i t]
    exact PolygonCell.reflectionHomeomorph_side _ _
noncomputable def preHomeomorph (e : UnorientedPresentationIso P Q) :
    P.PolygonalPreRealization ≃ₜ Q.PolygonalPreRealization :=
  (IsHomeomorph.sigmaMap e.faceEquiv.bijective
      (fun f => (e.faceHomeomorph f).isHomeomorph)).homeomorph
    (Sigma.map e.faceEquiv fun f => e.faceHomeomorph f)
@[simp]
theorem preHomeomorph_apply_snd (e : UnorientedPresentationIso P Q)
    (x : P.PolygonalPreRealization) :
    (e.preHomeomorph x).2 = e.faceHomeomorph x.1 x.2 :=
  rfl
noncomputable def mapOccurrence
    (e : UnorientedPresentationIso P Q) (validQ : Q.IsSurfaceValid) :
    P.BoundaryOccurrence → Q.BoundaryOccurrence
  | ⟨f, i⟩ => ⟨e.faceEquiv f, e.sideIndex validQ f i⟩
@[simp]
theorem mapOccurrence_dart
    (e : UnorientedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (o : P.BoundaryOccurrence) :
    (e.mapOccurrence validQ o).dart =
      if e.reverseFace o.1 then
        (e.edgeRelabeling.mapDart o.dart).flip
      else
        e.edgeRelabeling.mapDart o.dart := by
  rcases o with ⟨f, i⟩
  exact e.boundary_get_sideIndex validQ f i
theorem preHomeomorph_occurrenceSide_point
    (e : UnorientedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (o : P.BoundaryOccurrence) (t : unitInterval) :
    e.preHomeomorph ((P.occurrenceSide o).point t) =
      (Q.occurrenceSide (e.mapOccurrence validQ o)).point
        (e.sideParameter o.1 t) := by
  rcases o with ⟨f, i⟩
  apply Sigma.ext
  · rfl
  · simp only [preHomeomorph_apply_snd, PolygonGluing.Side.point]
    apply heq_of_eq
    exact e.faceHomeomorph_side validQ f i t
private theorem sideIndex_injective
    (e : UnorientedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (f : P.Face) :
    Function.Injective (e.sideIndex validQ f) := by
  have horiented :
      Function.Injective (e.orientedSideIndex validQ f) := by
    intro i j hij
    let target :=
      Q.orientedBoundary ⟨e.faceEquiv f, e.reverseFace f⟩
    have hlen : (P.boundary f).length = target.length := by
      simpa only [target, Q.orientedBoundary_length] using e.boundary_length_eq f
    have hmod :
        i.val + e.faceRotation f ≡ j.val + e.faceRotation f
          [MOD target.length] := by
      exact congrArg Fin.val hij
    have hcancel :
        i.val ≡ j.val [MOD target.length] :=
      Nat.ModEq.add_right_cancel' (e.faceRotation f) hmod
    apply Fin.ext
    unfold Nat.ModEq at hcancel
    rw [← hlen, Nat.mod_eq_of_lt i.isLt,
      Nat.mod_eq_of_lt j.isLt] at hcancel
    exact hcancel
  intro i j hij
  apply horiented
  have hcast :
      (e.orientedSideIndex validQ f i).cast
          (Q.orientedBoundary_length
            (⟨e.faceEquiv f, e.reverseFace f⟩ : Q.OrientedFace)) =
        (e.orientedSideIndex validQ f j).cast
          (Q.orientedBoundary_length
            (⟨e.faceEquiv f, e.reverseFace f⟩ : Q.OrientedFace)) := by
    by_cases hreverse : e.reverseFace f = true
    · have hrev :
        ((e.orientedSideIndex validQ f i).cast
            (Q.orientedBoundary_length
              (⟨e.faceEquiv f, e.reverseFace f⟩ : Q.OrientedFace))).rev =
          ((e.orientedSideIndex validQ f j).cast
            (Q.orientedBoundary_length
              (⟨e.faceEquiv f, e.reverseFace f⟩ : Q.OrientedFace))).rev := by
        simpa only [sideIndex, if_pos hreverse] using hij
      exact Fin.rev_injective hrev
    · simpa only [sideIndex, if_neg hreverse] using hij
  exact Fin.cast_injective
    (Q.orientedBoundary_length
      (⟨e.faceEquiv f, e.reverseFace f⟩ : Q.OrientedFace)) hcast
theorem mapOccurrence_injective
    (e : UnorientedPresentationIso P Q) (validQ : Q.IsSurfaceValid) :
    Function.Injective (e.mapOccurrence validQ) := by
  rintro ⟨f, i⟩ ⟨g, j⟩ h
  have hface : f = g := by
    apply e.faceEquiv.injective
    exact congrArg Sigma.fst h
  subst g
  have hindex : i = j := by
    apply e.sideIndex_injective validQ f
    exact eq_of_heq ((Sigma.ext_iff.mp h).2)
  subst j
  rfl
@[simp]
theorem mapOccurrence_edge
    (e : UnorientedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (o : P.BoundaryOccurrence) :
    (e.mapOccurrence validQ o).edge = e.edgeEquiv o.edge := by
  change edgeOfDart (e.mapOccurrence validQ o).dart =
    e.edgeEquiv (edgeOfDart o.dart)
  rw [e.mapOccurrence_dart]
  cases e.reverseFace o.1 <;>
    simp [EdgeRelabeling.edgeOfDart_mapDart, edgeOfDart_flip]
noncomputable def rawOccurrenceEquiv (e : UnorientedPresentationIso P Q) :
    P.BoundaryOccurrence ≃ Q.BoundaryOccurrence :=
  Equiv.sigmaCongr e.faceEquiv fun f =>
    (Fin.castOrderIso (e.boundary_length_eq f)).toEquiv
noncomputable def occurrenceEquiv
    (e : UnorientedPresentationIso P Q) (validQ : Q.IsSurfaceValid) :
    P.BoundaryOccurrence ≃ Q.BoundaryOccurrence :=
  Equiv.ofBijective (e.mapOccurrence validQ)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨e.mapOccurrence_injective validQ,
        Fintype.card_congr e.rawOccurrenceEquiv⟩)
@[simp]
theorem mapOccurrence_occurrenceEquiv_symm
    (e : UnorientedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (o : Q.BoundaryOccurrence) :
    e.mapOccurrence validQ ((e.occurrenceEquiv validQ).symm o) = o :=
  (e.occurrenceEquiv validQ).apply_symm_apply o
def transportDirection (sourceReverse targetReverse : Bool) :
    PolygonGluing.ParameterDirection → PolygonGluing.ParameterDirection
  | .same =>
      if sourceReverse = targetReverse then .same else .opposite
  | .opposite =>
      if sourceReverse = targetReverse then .opposite else .same
theorem transportDirection_parameter
    (sourceReverse targetReverse : Bool)
    (direction : PolygonGluing.ParameterDirection) (t : unitInterval) :
    (transportDirection sourceReverse targetReverse direction).homeomorph
        (if sourceReverse then unitInterval.symm t else t) =
      if targetReverse then
        unitInterval.symm (direction.homeomorph t)
      else
        direction.homeomorph t := by
  cases sourceReverse <;> cases targetReverse <;> cases direction <;>
    simp [transportDirection, PolygonGluing.ParameterDirection.homeomorph_opposite_apply,
      unitInterval.symm_symm]
noncomputable def mapPairing
    (e : UnorientedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (pairing : P.BoundaryPairing) : Q.BoundaryPairing where
  source := e.mapOccurrence validQ pairing.source
  target := e.mapOccurrence validQ pairing.target
  source_ne_target :=
    (e.mapOccurrence_injective validQ).ne pairing.source_ne_target
  source_not_boundary := by
    rw [e.mapOccurrence_edge]
    exact (e.isBoundaryEdge_iff pairing.source.edge).not.mp
      pairing.source_not_boundary
  target_not_boundary := by
    rw [e.mapOccurrence_edge]
    exact (e.isBoundaryEdge_iff pairing.target.edge).not.mp
      pairing.target_not_boundary
  direction := transportDirection
    (e.reverseFace pairing.source.1)
    (e.reverseFace pairing.target.1)
    pairing.direction
  compatible := by
    rw [e.mapOccurrence_dart, e.mapOccurrence_dart]
    cases hs : e.reverseFace pairing.source.1 <;>
      cases ht : e.reverseFace pairing.target.1 <;>
        cases hd : pairing.direction
    all_goals
      have hcompatible := pairing.compatible
      simp only [hd] at hcompatible
      simp only [↓reduceIte, transportDirection,
        Bool.false_eq_true, Bool.true_eq_false,
        SignedDart.flip_flip]
      first
      | simpa only [EdgeRelabeling.mapDart_flip,
          SignedDart.flip_flip] using
          congrArg e.edgeRelabeling.mapDart hcompatible
      | simpa only [EdgeRelabeling.mapDart_flip,
          SignedDart.flip_flip] using
          congrArg SignedDart.flip
            (congrArg e.edgeRelabeling.mapDart hcompatible)
theorem preHomeomorph_pairing_source_point
    (e : UnorientedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (pairing : P.BoundaryPairing) (t : unitInterval) :
    e.preHomeomorph (pairing.identification.source.point t) =
      (e.mapPairing validQ pairing).identification.source.point
        (e.sideParameter pairing.source.1 t) := by
  exact e.preHomeomorph_occurrenceSide_point validQ pairing.source t
theorem preHomeomorph_pairing_target_point
    (e : UnorientedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (pairing : P.BoundaryPairing) (t : unitInterval) :
    e.preHomeomorph (pairing.identification.target.point t) =
      (e.mapPairing validQ pairing).identification.target.point
        (e.sideParameter pairing.target.1 t) := by
  exact e.preHomeomorph_occurrenceSide_point validQ pairing.target t
theorem mapPairing_parameter_sideParameter
    (e : UnorientedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (pairing : P.BoundaryPairing) (t : unitInterval) :
    (e.mapPairing validQ pairing).identification.parameter
        (e.sideParameter pairing.source.1 t) =
      e.sideParameter pairing.target.1
        (pairing.identification.parameter t) := by
  exact transportDirection_parameter
    (e.reverseFace pairing.source.1)
    (e.reverseFace pairing.target.1)
    pairing.direction t
theorem preHomeomorph_generator_related
    (e : UnorientedPresentationIso P Q) (_validP : P.IsSurfaceValid)
    (validQ : Q.IsSurfaceValid) (pairing : P.BoundaryPairing)
    (t : unitInterval) :
    Q.PolygonalGluingRel validQ
      (e.preHomeomorph (pairing.identification.source.point t))
      (e.preHomeomorph
        (pairing.identification.target.point
          (pairing.identification.parameter t))) := by
  rw [e.preHomeomorph_pairing_source_point,
    e.preHomeomorph_pairing_target_point,
    ← e.mapPairing_parameter_sideParameter]
  exact PolygonGluing.related_of_mem
    (e.mapPairing validQ pairing).identification
    (pairing_identification_mem validQ (e.mapPairing validQ pairing))
    (e.sideParameter pairing.source.1 t)
theorem preHomeomorph_related
    (e : UnorientedPresentationIso P Q) (validP : P.IsSurfaceValid)
    (validQ : Q.IsSurfaceValid) {x y : P.PolygonalPreRealization}
    (hxy : P.PolygonalGluingRel validP x y) :
    Q.PolygonalGluingRel validQ (e.preHomeomorph x) (e.preHomeomorph y) := by
  change Relation.EqvGen
    (PolygonGluing.Generator (P.polygonalIdentifications validP)) x y at hxy
  induction hxy with
  | rel x y hgenerator =>
      cases hgenerator with
      | glue identification hmem t =>
          rcases hmem with ⟨pairing, rfl⟩
          exact e.preHomeomorph_generator_related validP validQ pairing t
  | refl =>
      exact Relation.EqvGen.refl _
  | symm _ _ _ ih =>
      exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ =>
      exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
theorem preHomeomorph_symm_occurrenceSide_point
    (e : UnorientedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (o : Q.BoundaryOccurrence) (t : unitInterval) :
    e.preHomeomorph.symm ((Q.occurrenceSide o).point t) =
      (P.occurrenceSide ((e.occurrenceEquiv validQ).symm o)).point
        (e.sideParameter ((e.occurrenceEquiv validQ).symm o).1 t) := by
  apply e.preHomeomorph.injective
  rw [e.preHomeomorph.apply_symm_apply]
  rw [e.preHomeomorph_occurrenceSide_point validQ]
  rw [e.mapOccurrence_occurrenceEquiv_symm validQ]
  rw [e.sideParameter_sideParameter]
theorem occurrenceEquiv_symm_mapDart
    (e : UnorientedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (o : Q.BoundaryOccurrence) :
    e.edgeRelabeling.mapDart ((e.occurrenceEquiv validQ).symm o).dart =
      if e.reverseFace ((e.occurrenceEquiv validQ).symm o).1 then
        o.dart.flip
      else
        o.dart := by
  let p := (e.occurrenceEquiv validQ).symm o
  have hdart := e.mapOccurrence_dart validQ p
  rw [e.mapOccurrence_occurrenceEquiv_symm validQ] at hdart
  cases hreverse : e.reverseFace p.1
  · simpa [p, hreverse] using hdart.symm
  · have hflipped := congrArg SignedDart.flip hdart.symm
    simpa [p, hreverse] using hflipped
theorem occurrenceEquiv_symm_edge
    (e : UnorientedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (o : Q.BoundaryOccurrence) :
    e.edgeEquiv ((e.occurrenceEquiv validQ).symm o).edge = o.edge := by
  rw [← e.mapOccurrence_edge validQ]
  rw [e.mapOccurrence_occurrenceEquiv_symm validQ]
noncomputable def comapPairing
    (e : UnorientedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (pairing : Q.BoundaryPairing) : P.BoundaryPairing where
  source := (e.occurrenceEquiv validQ).symm pairing.source
  target := (e.occurrenceEquiv validQ).symm pairing.target
  source_ne_target :=
    (e.occurrenceEquiv validQ).symm.injective.ne pairing.source_ne_target
  source_not_boundary := by
    apply (e.isBoundaryEdge_iff
      ((e.occurrenceEquiv validQ).symm pairing.source).edge).not.mpr
    rw [e.occurrenceEquiv_symm_edge validQ]
    exact pairing.source_not_boundary
  target_not_boundary := by
    apply (e.isBoundaryEdge_iff
      ((e.occurrenceEquiv validQ).symm pairing.target).edge).not.mpr
    rw [e.occurrenceEquiv_symm_edge validQ]
    exact pairing.target_not_boundary
  direction := transportDirection
    (e.reverseFace ((e.occurrenceEquiv validQ).symm pairing.source).1)
    (e.reverseFace ((e.occurrenceEquiv validQ).symm pairing.target).1)
    pairing.direction
  compatible := by
    let source := (e.occurrenceEquiv validQ).symm pairing.source
    let target := (e.occurrenceEquiv validQ).symm pairing.target
    have hsource := e.occurrenceEquiv_symm_mapDart validQ pairing.source
    have htarget := e.occurrenceEquiv_symm_mapDart validQ pairing.target
    change
      e.edgeRelabeling.mapDart source.dart =
        if e.reverseFace source.1 then pairing.source.dart.flip
        else pairing.source.dart at hsource
    change
      e.edgeRelabeling.mapDart target.dart =
        if e.reverseFace target.1 then pairing.target.dart.flip
        else pairing.target.dart at htarget
    change
      match transportDirection
          (e.reverseFace source.1) (e.reverseFace target.1)
          pairing.direction with
        | .same => target.dart = source.dart
        | .opposite => target.dart = source.dart.flip
    cases hs : e.reverseFace source.1 <;>
      cases ht : e.reverseFace target.1 <;>
        cases hd : pairing.direction
    all_goals
      apply e.edgeRelabeling.dartEquiv.injective
      simp only [EdgeRelabeling.dartEquiv_apply,
        EdgeRelabeling.mapDart_flip]
      have hcompatible := pairing.compatible
      simp only [hd] at hcompatible
      simp only [hs, ht, Bool.false_eq_true,
        ↓reduceIte] at hsource htarget
      first
      | simpa only [hsource, htarget,
          Bool.false_eq_true, Bool.true_eq_false,
          ↓reduceIte, SignedDart.flip_flip] using hcompatible
      | simpa only [hsource, htarget,
          Bool.false_eq_true, Bool.true_eq_false,
          ↓reduceIte, SignedDart.flip_flip] using
          congrArg SignedDart.flip hcompatible
theorem preHomeomorph_symm_pairing_source_point
    (e : UnorientedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (pairing : Q.BoundaryPairing) (t : unitInterval) :
    e.preHomeomorph.symm (pairing.identification.source.point t) =
      (e.comapPairing validQ pairing).identification.source.point
        (e.sideParameter
          ((e.occurrenceEquiv validQ).symm pairing.source).1 t) := by
  exact e.preHomeomorph_symm_occurrenceSide_point validQ pairing.source t
theorem preHomeomorph_symm_pairing_target_point
    (e : UnorientedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (pairing : Q.BoundaryPairing) (t : unitInterval) :
    e.preHomeomorph.symm (pairing.identification.target.point t) =
      (e.comapPairing validQ pairing).identification.target.point
        (e.sideParameter
          ((e.occurrenceEquiv validQ).symm pairing.target).1 t) := by
  exact e.preHomeomorph_symm_occurrenceSide_point validQ pairing.target t
theorem comapPairing_parameter_sideParameter
    (e : UnorientedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (pairing : Q.BoundaryPairing) (t : unitInterval) :
    (e.comapPairing validQ pairing).identification.parameter
        (e.sideParameter
          ((e.occurrenceEquiv validQ).symm pairing.source).1 t) =
      e.sideParameter
        ((e.occurrenceEquiv validQ).symm pairing.target).1
        (pairing.identification.parameter t) := by
  exact transportDirection_parameter
    (e.reverseFace ((e.occurrenceEquiv validQ).symm pairing.source).1)
    (e.reverseFace ((e.occurrenceEquiv validQ).symm pairing.target).1)
    pairing.direction t
theorem preHomeomorph_symm_generator_related
    (e : UnorientedPresentationIso P Q) (validP : P.IsSurfaceValid)
    (validQ : Q.IsSurfaceValid) (pairing : Q.BoundaryPairing)
    (t : unitInterval) :
    P.PolygonalGluingRel validP
      (e.preHomeomorph.symm (pairing.identification.source.point t))
      (e.preHomeomorph.symm
        (pairing.identification.target.point
          (pairing.identification.parameter t))) := by
  rw [e.preHomeomorph_symm_pairing_source_point,
    e.preHomeomorph_symm_pairing_target_point,
    ← e.comapPairing_parameter_sideParameter]
  exact PolygonGluing.related_of_mem
    (e.comapPairing validQ pairing).identification
    (pairing_identification_mem validP (e.comapPairing validQ pairing))
    (e.sideParameter
      ((e.occurrenceEquiv validQ).symm pairing.source).1 t)
theorem preHomeomorph_symm_related
    (e : UnorientedPresentationIso P Q) (validP : P.IsSurfaceValid)
    (validQ : Q.IsSurfaceValid) {x y : Q.PolygonalPreRealization}
    (hxy : Q.PolygonalGluingRel validQ x y) :
    P.PolygonalGluingRel validP
      (e.preHomeomorph.symm x) (e.preHomeomorph.symm y) := by
  change Relation.EqvGen
    (PolygonGluing.Generator (Q.polygonalIdentifications validQ)) x y at hxy
  induction hxy with
  | rel x y hgenerator =>
      cases hgenerator with
      | glue identification hmem t =>
          rcases hmem with ⟨pairing, rfl⟩
          exact e.preHomeomorph_symm_generator_related validP validQ pairing t
  | refl =>
      exact Relation.EqvGen.refl _
  | symm _ _ _ ih =>
      exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ =>
      exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
theorem preHomeomorph_related_iff
    (e : UnorientedPresentationIso P Q) (validP : P.IsSurfaceValid)
    (validQ : Q.IsSurfaceValid) (x y : P.PolygonalPreRealization) :
    P.PolygonalGluingRel validP x y ↔
      Q.PolygonalGluingRel validQ (e.preHomeomorph x) (e.preHomeomorph y) := by
  constructor
  · exact e.preHomeomorph_related validP validQ
  · intro hxy
    simpa only [e.preHomeomorph.symm_apply_apply] using
      e.preHomeomorph_symm_related validP validQ hxy
noncomputable def realizationHomeomorph
    (e : UnorientedPresentationIso P Q) (validP : P.IsSurfaceValid)
    (validQ : Q.IsSurfaceValid) :
    P.PolygonalRealization validP ≃ₜ Q.PolygonalRealization validQ :=
  PolygonGluing.realizationCongr e.preHomeomorph
    (e.preHomeomorph_related_iff validP validQ)
theorem polygonallyEquivalent
    (e : UnorientedPresentationIso P Q) (validP : P.IsSurfaceValid)
    (validQ : Q.IsSurfaceValid) :
    P.PolygonallyEquivalent Q validP validQ :=
  ⟨e.realizationHomeomorph validP validQ⟩
end UnorientedPresentationIso
end FiniteCyclicPresentation
end LeanEval.Topology.ClassificationOfSurfaces
end

section
open LeanEval.Topology.ClassificationOfSurfaces
open SurfaceCellComplex (SignedDart)
namespace SurfaceWordAlphabet
def asDart {n : ℕ} (a : Fin n × Bool) : SignedDart (Fin n) :=
  if a.2 then .neg a.1 else .pos a.1

end SurfaceWordAlphabet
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
def read : Family → FiniteCyclicPresentation
  | ⟨n,ws⟩ => ⟨n,ws.map (List.map SurfaceWordAlphabet.asDart)⟩
theorem code_read {n : ℕ} (u : L n) : code (SurfaceWordAlphabet.asDart u) = u := by
  rcases u with ⟨e,b⟩; cases b <;> rfl
theorem read_code {n : ℕ} (d : SignedDart (Fin n)) : SurfaceWordAlphabet.asDart (code d) = d := by cases d <;> rfl
theorem raw_read (F : Family) : raw (read F) = F := by
  rcases F with ⟨n,ws⟩
  simp [raw,words,read,List.map_map,Function.comp_def,code_read]
theorem read_raw (P : FiniteCyclicPresentation) : read (raw P) = P := by
  rcases P with ⟨n,ws⟩
  simp [raw,words,read,List.map_map,Function.comp_def,read_code]
abbrev space (F : Family) := Quot (Raw F.2)
def home (P : FiniteCyclicPresentation) (h : P.IsSurfaceValid) : P.PolygonalRealization h ≃ₜ space (raw P) := surface P h

def good (F : Family) := F.2 ≠ [] ∧ [] ∉ F.2 ∧
    (∀ i j : Fin F.2.length, (F.2.get i).IsRotated (F.2.get j) → i = j) ∧
    (∀ a : Fin F.1, let c := (F.2.flatten.map Prod.fst).count a; c = 1 ∨ c = 2)

theorem count_faces {n : ℕ} (ws : List (List (SignedDart (Fin n)))) (a : Fin n) :
  ((ws.map (List.map code)).flatten.map Prod.fst).count a =
    ∑ f : Fin ws.length, (((ws.get f).map edgeOfDart).count a) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons,List.flatten_cons,List.map_append,List.count_append,List.length_cons,
      Fin.sum_univ_succ,List.get_cons_zero,List.map_map,Function.comp_def,code_fst] at ih ⊢
    rw [ih]
    rfl

theorem valid_of_good (P : FiniteCyclicPresentation) (goodF : good (raw P)) : P.IsSurfaceValid := by
  rcases goodF with ⟨ne,nobare,unique,cap⟩
  refine ⟨?_,?_,?_,?_⟩
  · have ne' : P.faces≠[] := fun h => ne (by simp [raw,words,h])
    exact ⟨⟨0,List.length_pos_iff.mpr ne'⟩⟩
  · intro f empty
    apply nobare
    have hf := List.get_mem (words P) (fi P f)
    rwa [word_eq,empty,List.map_nil] at hf
  · intro f g r
    apply (fi P).injective
    apply unique
    change ((words P).get (fi P f)).IsRotated ((words P).get (fi P g))
    simpa only [word_eq] using r.map code
  · intro a
    have h := cap a
    change ((P.faces.map (List.map code)).flatten.map Prod.fst).count a=1 ∨ ((P.faces.map (List.map code)).flatten.map Prod.fst).count a=2 at h
    rw [count_faces] at h
    exact h

theorem good_of_valid (P : FiniteCyclicPresentation) (v : P.IsSurfaceValid) : good (raw P) := by
  obtain ⟨⟨f₀⟩,hn,har,hm⟩ := v
  refine ⟨List.ne_nil_of_length_pos (Nat.zero_lt_of_lt (fi P f₀).isLt),?_,?_,?_⟩
  · intro empty
    obtain ⟨w,hw,he⟩ := List.mem_map.mp empty
    obtain ⟨f,rfl⟩ := List.get_of_mem hw
    exact hn f (List.map_eq_nil_iff.mp he)
  · intro i j h
    obtain ⟨i,rfl⟩ := (fi P).surjective i
    obtain ⟨j,rfl⟩ := (fi P).surjective j
    apply congrArg (fi P)
    apply har
    change ((words P).get (fi P i)).IsRotated ((words P).get (fi P j)) at h
    rw [word_eq,word_eq] at h
    simpa [List.map_map,Function.comp_def,read_code] using h.map SurfaceWordAlphabet.asDart
  · intro a
    change Fin P.edgeCount at a
    change ((P.faces.map (List.map code)).flatten.map Prod.fst).count a=1 ∨ ((P.faces.map (List.map code)).flatten.map Prod.fst).count a=2
    rw [count_faces]
    exact hm a
end
end PoincareRawPolygon
end
section
open LeanEval.Topology.ClassificationOfSurfaces FiniteCyclicPresentation
open SurfaceCellComplex (SignedDart)
namespace PoincareRawPolygon
noncomputable section
def orient {n : ℕ} (b : Bool) (u : List (L n)) := if b then u.reverse.map (fun s => (s.1,!s.2)) else u
def RIso (X Y : Family) := ∃ (ρ : Fin X.1 ≃ Fin Y.1) (flip : Fin X.1 → Bool)
      (σ : Fin X.2.length ≃ Fin Y.2.length) (rev : Fin X.2.length → Bool),
    ∀ i, ((X.2.get i).map (fun s => (ρ s.1,if flip s.1 then !s.2 else s.2))).IsRotated
      (orient (rev i) (Y.2.get (σ i)))

theorem raw_surjective : Function.Surjective raw := fun q => ⟨read q,raw_read q⟩

theorem map_code_flip {n : ℕ} (d : SignedDart (Fin n)) : code d.flip = ((code d).1,!(code d).2) := by cases d <;> rfl
theorem orient_code {n : ℕ} (b : Bool) (v : List (SignedDart (Fin n))) :
  orient b (v.map code) = ((if b then inverseWord v else v).map code) := by
  cases b <;> simp [orient,inverseWord,List.map_map,Function.comp_def,map_code_flip,List.map_reverse]

def nameFun {m n : ℕ} (r : EdgeRelabeling (Fin m) (Fin n)) (x : L m) : L n :=
  (r.edgeEquiv x.1, if r.reverse x.1 then !x.2 else x.2)

theorem name_code {m n : ℕ} (r : EdgeRelabeling (Fin m) (Fin n)) (d : SignedDart (Fin m)) :
  nameFun r (code d) = code (r.mapDart d) := by
  cases d with
  | pos e => cases h : r.reverse e <;> simp [nameFun,EdgeRelabeling.mapDart,code,h]
  | neg e => cases h : r.reverse e <;> simp [nameFun,EdgeRelabeling.mapDart,code,h]

theorem RIso_iff (P Q : FiniteCyclicPresentation) :
    RIso (raw P) (raw Q) ↔ Nonempty (UnorientedPresentationIso P Q) := by
  constructor
  · rintro ⟨ρ,flip,σ,rev,rot⟩
    let r : EdgeRelabeling P.Edge Q.Edge := ⟨ρ,flip⟩
    let s : P.Face ≃ Q.Face := ((fi P).trans σ).trans (fi Q).symm
    refine ⟨⟨r,s,fun f => rev (fi P f),?_⟩⟩
    intro f
    have hr := rot (fi P f)
    change (((words P).get (fi P f)).map (nameFun r)).IsRotated (orient (rev (fi P f)) ((words Q).get (σ (fi P f)))) at hr
    have eq : σ (fi P f) = fi Q (s f) := ((fi Q).apply_symm_apply _).symm
    rw [eq,word_eq,word_eq,orient_code] at hr
    have hh := hr.map SurfaceWordAlphabet.asDart
    simpa [orientedBoundary,List.map_map,Function.comp_def,name_code,read_code] using hh
  · rintro ⟨e⟩
    let s := (((fi P).symm.trans e.faceEquiv).trans (fi Q))
    refine ⟨e.edgeEquiv,e.edgeRelabeling.reverse,s,fun i => e.reverseFace ((fi P).symm i),?_⟩
    intro i
    obtain ⟨f,rfl⟩ := (fi P).surjective i
    have hs : s (fi P f) = fi Q (e.faceEquiv f) := by simp [s]
    change (((words P).get (fi P f)).map (nameFun e.edgeRelabeling)).IsRotated
      (orient (e.reverseFace ((fi P).symm (fi P f))) ((words Q).get (s (fi P f))))
    rw [hs,(fi P).symm_apply_apply,word_eq,word_eq,orient_code]
    simpa [orientedBoundary,List.map_map,Function.comp_def,name_code] using (e.boundary_rotated f).map code

theorem iso_home (X Y : Family) (vx : good X) (vy : good Y) (h : RIso X Y) :
    Nonempty (space X ≃ₜ space Y) := by
  obtain ⟨P,rfl⟩ := raw_surjective X
  obtain ⟨Q,rfl⟩ := raw_surjective Y
  let vp := valid_of_good P vx
  let vq := valid_of_good Q vy
  obtain ⟨e⟩ := (RIso_iff P Q).mp h
  obtain ⟨g⟩ := e.polygonallyEquivalent vp vq
  exact ⟨((home P vp).symm.trans g).trans (home Q vq)⟩
end
end PoincareRawPolygon
end
theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R2_H2_R1.H1 :=
  PoincareRawPolygon.iso_home
