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
@[simp]
theorem dart_mk (P : FiniteCyclicPresentation) (f : P.Face)
    (i : Fin (P.boundary f).length) :
    (show P.BoundaryOccurrence from ⟨f, i⟩).dart = (P.boundary f).get i :=
  rfl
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
@[simp]
theorem card_edgeOccurrences (P : FiniteCyclicPresentation) (e : P.Edge) :
    (P.edgeOccurrences e).card = P.edgeMultiplicity e :=
  (P.edgeMultiplicity_eq_card_edgeOccurrences e).symm
private theorem dart_eq_or_eq_flip_iff_edge_eq
    {P : FiniteCyclicPresentation} (x d : P.Dart) :
    x = d ∨ x = d.flip ↔ edgeOfDart x = edgeOfDart d := by
  cases x <;> cases d <;> simp [edgeOfDart, SignedDart.flip]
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
theorem edgeMultiplicity_eq_two_of_not_boundary
    {P : FiniteCyclicPresentation} (h : P.IsSurfaceValid) {e : P.Edge}
    (he : ¬P.IsBoundaryEdge e) :
    P.edgeMultiplicity e = 2 := by
  rcases h.2.2.2 e with hone | htwo
  · exact False.elim (he hone)
  · exact htwo
theorem exists_unique_partner
    {P : FiniteCyclicPresentation} (h : P.IsSurfaceValid)
    (source : P.BoundaryOccurrence)
    (hsource : ¬P.IsBoundaryEdge source.edge) :
    ∃! target : P.BoundaryOccurrence,
      source ≠ target ∧ target.edge = source.edge := by
  have hcard : (P.edgeOccurrences source.edge).card = 2 := by
    rw [P.card_edgeOccurrences]
    exact h.edgeMultiplicity_eq_two_of_not_boundary hsource
  obtain ⟨o₁, o₂, hne, hindices⟩ := Finset.card_eq_two.mp hcard
  have hcover (o : P.BoundaryOccurrence) (ho : o.edge = source.edge) :
      o = o₁ ∨ o = o₂ := by
    have hmem : o ∈ P.edgeOccurrences source.edge :=
      (P.mem_edgeOccurrences source.edge o).mpr ho
    simpa [hindices] using hmem
  have ho₁ : o₁.edge = source.edge := by
    apply (P.mem_edgeOccurrences source.edge o₁).mp
    simp [hindices]
  have ho₂ : o₂.edge = source.edge := by
    apply (P.mem_edgeOccurrences source.edge o₂).mp
    simp [hindices]
  rcases hcover source rfl with hsource₁ | hsource₂
  · refine ⟨o₂, ⟨hsource₁.trans_ne hne, ho₂⟩, ?_⟩
    intro target htarget
    rcases hcover target htarget.2 with htarget₁ | htarget₂
    · exact False.elim (htarget.1 (hsource₁.trans htarget₁.symm))
    · exact htarget₂
  · refine ⟨o₁, ⟨hsource₂.trans_ne hne.symm, ho₁⟩, ?_⟩
    intro target htarget
    rcases hcover target htarget.2 with htarget₁ | htarget₂
    · exact htarget₁
    · exact False.elim (htarget.1 (hsource₂.trans htarget₂.symm))
theorem exists_pairing_source
    {P : FiniteCyclicPresentation} (h : P.IsSurfaceValid)
    (source : P.BoundaryOccurrence)
    (hsource : ¬P.IsBoundaryEdge source.edge) :
    ∃ pairing : P.BoundaryPairing, pairing.source = source := by
  obtain ⟨target, ⟨hne, hedge⟩, _hunique⟩ :=
    h.exists_unique_partner source hsource
  have htarget : ¬P.IsBoundaryEdge target.edge := by
    rw [hedge]
    exact hsource
  rcases (dart_eq_or_eq_flip_iff_edge_eq target.dart source.dart).mpr hedge with
    hsame | hopposite
  · exact ⟨⟨source, target, hne, hsource, htarget, .same, hsame⟩, rfl⟩
  · exact ⟨⟨source, target, hne, hsource, htarget, .opposite, hopposite⟩, rfl⟩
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
theorem rotate_target_boundary (e : SignedPresentationIso P Q) (f : P.Face) :
    (Q.boundary (e.faceEquiv f)).rotate (e.faceRotation f) =
      (P.boundary f).map e.edgeRelabeling.mapDart :=
  Classical.choose_spec (e.boundary_rotated f).symm
noncomputable def sideIndex (e : SignedPresentationIso P Q)
    (validQ : Q.IsSurfaceValid) (f : P.Face)
    (i : Fin (P.boundary f).length) :
    Fin (Q.boundary (e.faceEquiv f)).length := by
  have hpos : 0 < (Q.boundary (e.faceEquiv f)).length :=
    List.length_pos_of_ne_nil (validQ.2.1 (e.faceEquiv f))
  exact ⟨(i.val + e.faceRotation f) %
    (Q.boundary (e.faceEquiv f)).length, Nat.mod_lt _ hpos⟩
theorem boundary_get_sideIndex (e : SignedPresentationIso P Q)
    (validQ : Q.IsSurfaceValid) (f : P.Face)
    (i : Fin (P.boundary f).length) :
    (Q.boundary (e.faceEquiv f)).get (e.sideIndex validQ f i) =
      e.edgeRelabeling.mapDart ((P.boundary f).get i) := by
  let target := Q.boundary (e.faceEquiv f)
  let mapped := (P.boundary f).map e.edgeRelabeling.mapDart
  have hrot : target.rotate (e.faceRotation f) = mapped :=
    e.rotate_target_boundary f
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
  have htarget :
      target.get
          ⟨(i.val + e.faceRotation f) % target.length,
            Nat.mod_lt _ (List.length_pos_of_ne_nil
              (validQ.2.1 (e.faceEquiv f)))⟩ =
        e.edgeRelabeling.mapDart ((P.boundary f).get i) := by
    rw [← Option.some_inj, ← hpoint]
    simp
  exact htarget
noncomputable def faceHomeomorph (e : SignedPresentationIso P Q) (f : P.Face) :
    PolygonCell (P.boundary f).length ≃ₜ
      PolygonCell (Q.boundary (e.faceEquiv f)).length :=
  PolygonCell.rotateHomeomorph (e.boundary_length_eq f) (e.faceRotation f)
noncomputable def preHomeomorph (e : SignedPresentationIso P Q) :
    P.PolygonalPreRealization ≃ₜ Q.PolygonalPreRealization :=
  (IsHomeomorph.sigmaMap e.faceEquiv.bijective
      (fun f => (e.faceHomeomorph f).isHomeomorph)).homeomorph
    (Sigma.map e.faceEquiv fun f => e.faceHomeomorph f)
@[simp]
theorem preHomeomorph_apply_snd (e : SignedPresentationIso P Q)
    (x : P.PolygonalPreRealization) :
    (e.preHomeomorph x).2 = e.faceHomeomorph x.1 x.2 :=
  rfl
theorem preHomeomorph_side (e : SignedPresentationIso P Q)
    (validQ : Q.IsSurfaceValid) (f : P.Face)
    (i : Fin (P.boundary f).length) (t : unitInterval) :
    e.preHomeomorph ⟨f, PolygonCell.side i t⟩ =
      ⟨e.faceEquiv f, PolygonCell.side (e.sideIndex validQ f i) t⟩ := by
  apply Sigma.ext
  · rfl
  · simp only [preHomeomorph_apply_snd, faceHomeomorph]
    apply heq_of_eq
    exact PolygonCell.rotateHomeomorph_side_of_eq
        (e.boundary_length_eq f)
        (List.length_pos_of_ne_nil (validQ.2.1 (e.faceEquiv f)))
        (e.faceRotation f) i t
noncomputable def mapOccurrence (e : SignedPresentationIso P Q)
    (validQ : Q.IsSurfaceValid) :
    P.BoundaryOccurrence → Q.BoundaryOccurrence
  | ⟨f, i⟩ => ⟨e.faceEquiv f, e.sideIndex validQ f i⟩
theorem mapOccurrence_dart (e : SignedPresentationIso P Q)
    (validQ : Q.IsSurfaceValid) (o : P.BoundaryOccurrence) :
    (e.mapOccurrence validQ o).dart =
      e.edgeRelabeling.mapDart o.dart := by
  rcases o with ⟨f, i⟩
  exact e.boundary_get_sideIndex validQ f i
private theorem sideIndex_injective (e : SignedPresentationIso P Q)
    (validQ : Q.IsSurfaceValid) (f : P.Face) :
    Function.Injective (e.sideIndex validQ f) := by
  intro i j hij
  have hlen := e.boundary_length_eq f
  have hmod :
      i.val + e.faceRotation f ≡ j.val + e.faceRotation f
        [MOD (Q.boundary (e.faceEquiv f)).length] := by
    exact congrArg Fin.val hij
  have hcancel :
      i.val ≡ j.val [MOD (Q.boundary (e.faceEquiv f)).length] :=
    Nat.ModEq.add_right_cancel' (e.faceRotation f) hmod
  apply Fin.ext
  unfold Nat.ModEq at hcancel
  rw [← hlen, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hcancel
  exact hcancel
theorem mapOccurrence_injective (e : SignedPresentationIso P Q)
    (validQ : Q.IsSurfaceValid) :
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
theorem mapOccurrence_edge (e : SignedPresentationIso P Q)
    (validQ : Q.IsSurfaceValid) (o : P.BoundaryOccurrence) :
    (e.mapOccurrence validQ o).edge = e.edgeEquiv o.edge := by
  rw [BoundaryOccurrence.edge, e.mapOccurrence_dart,
    EdgeRelabeling.edgeOfDart_mapDart]
  rfl
noncomputable def mapPairing (e : SignedPresentationIso P Q)
    (validQ : Q.IsSurfaceValid) (pairing : P.BoundaryPairing) :
    Q.BoundaryPairing where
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
  direction := pairing.direction
  compatible := by
    cases hdirection : pairing.direction
    · have hcompatible : pairing.target.dart = pairing.source.dart := by
        simpa only [hdirection] using pairing.compatible
      rw [e.mapOccurrence_dart, e.mapOccurrence_dart, hcompatible]
    · have hcompatible : pairing.target.dart = pairing.source.dart.flip := by
        simpa only [hdirection] using pairing.compatible
      rw [e.mapOccurrence_dart, e.mapOccurrence_dart, hcompatible,
        EdgeRelabeling.mapDart_flip]
theorem preHomeomorph_occurrenceSide_point
    (e : SignedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (o : P.BoundaryOccurrence) (t : unitInterval) :
    e.preHomeomorph ((P.occurrenceSide o).point t) =
      (Q.occurrenceSide (e.mapOccurrence validQ o)).point t := by
  rcases o with ⟨f, i⟩
  exact e.preHomeomorph_side validQ f i t
noncomputable def rawOccurrenceEquiv (e : SignedPresentationIso P Q) :
    P.BoundaryOccurrence ≃ Q.BoundaryOccurrence :=
  Equiv.sigmaCongr e.faceEquiv fun f =>
    (Fin.castOrderIso (e.boundary_length_eq f)).toEquiv
noncomputable def occurrenceEquiv (e : SignedPresentationIso P Q)
    (validQ : Q.IsSurfaceValid) :
    P.BoundaryOccurrence ≃ Q.BoundaryOccurrence :=
  Equiv.ofBijective (e.mapOccurrence validQ)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨e.mapOccurrence_injective validQ,
        Fintype.card_congr e.rawOccurrenceEquiv⟩)
@[simp]
theorem mapOccurrence_occurrenceEquiv_symm
    (e : SignedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (o : Q.BoundaryOccurrence) :
    e.mapOccurrence validQ ((e.occurrenceEquiv validQ).symm o) = o :=
  (e.occurrenceEquiv validQ).apply_symm_apply o
theorem preHomeomorph_symm_occurrenceSide_point
    (e : SignedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (o : Q.BoundaryOccurrence) (t : unitInterval) :
    e.preHomeomorph.symm ((Q.occurrenceSide o).point t) =
      (P.occurrenceSide ((e.occurrenceEquiv validQ).symm o)).point t := by
  apply e.preHomeomorph.injective
  rw [e.preHomeomorph.apply_symm_apply]
  rw [e.preHomeomorph_occurrenceSide_point validQ]
  rw [e.mapOccurrence_occurrenceEquiv_symm validQ]
theorem occurrenceEquiv_symm_dart
    (e : SignedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (o : Q.BoundaryOccurrence) :
    e.edgeRelabeling.mapDart ((e.occurrenceEquiv validQ).symm o).dart =
      o.dart := by
  rw [← e.mapOccurrence_dart validQ]
  rw [e.mapOccurrence_occurrenceEquiv_symm validQ]
theorem occurrenceEquiv_symm_edge
    (e : SignedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (o : Q.BoundaryOccurrence) :
    e.edgeEquiv ((e.occurrenceEquiv validQ).symm o).edge = o.edge := by
  rw [← e.mapOccurrence_edge validQ]
  rw [e.mapOccurrence_occurrenceEquiv_symm validQ]
noncomputable def comapPairing (e : SignedPresentationIso P Q)
    (validQ : Q.IsSurfaceValid) (pairing : Q.BoundaryPairing) :
    P.BoundaryPairing where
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
  direction := pairing.direction
  compatible := by
    cases hdirection : pairing.direction
    · have hcompatible : pairing.target.dart = pairing.source.dart := by
        simpa only [hdirection] using pairing.compatible
      apply e.edgeRelabeling.dartEquiv.injective
      simpa only [EdgeRelabeling.dartEquiv_apply,
        e.occurrenceEquiv_symm_dart validQ] using hcompatible
    · have hcompatible : pairing.target.dart = pairing.source.dart.flip := by
        simpa only [hdirection] using pairing.compatible
      apply e.edgeRelabeling.dartEquiv.injective
      rw [EdgeRelabeling.dartEquiv_apply, EdgeRelabeling.dartEquiv_apply,
        EdgeRelabeling.mapDart_flip, e.occurrenceEquiv_symm_dart,
        e.occurrenceEquiv_symm_dart]
      exact hcompatible
theorem preHomeomorph_pairing_source_point
    (e : SignedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (pairing : P.BoundaryPairing) (t : unitInterval) :
    e.preHomeomorph (pairing.identification.source.point t) =
      ((e.mapPairing validQ pairing).identification.source.point t) := by
  exact e.preHomeomorph_occurrenceSide_point validQ pairing.source t
theorem preHomeomorph_pairing_target_point
    (e : SignedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (pairing : P.BoundaryPairing) (t : unitInterval) :
    e.preHomeomorph (pairing.identification.target.point t) =
      ((e.mapPairing validQ pairing).identification.target.point t) := by
  exact e.preHomeomorph_occurrenceSide_point validQ pairing.target t
theorem preHomeomorph_pairing_parameter_point
    (e : SignedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (pairing : P.BoundaryPairing) (t : unitInterval) :
    e.preHomeomorph
        (pairing.identification.target.point
          (pairing.identification.parameter t)) =
      (e.mapPairing validQ pairing).identification.target.point
        ((e.mapPairing validQ pairing).identification.parameter t) := by
  rw [e.preHomeomorph_pairing_target_point]
  rfl
theorem preHomeomorph_generator_related
    (e : SignedPresentationIso P Q) (_validP : P.IsSurfaceValid)
    (validQ : Q.IsSurfaceValid) (pairing : P.BoundaryPairing)
    (t : unitInterval) :
    Q.PolygonalGluingRel validQ
      (e.preHomeomorph (pairing.identification.source.point t))
      (e.preHomeomorph
        (pairing.identification.target.point
          (pairing.identification.parameter t))) := by
  rw [e.preHomeomorph_pairing_source_point,
    e.preHomeomorph_pairing_parameter_point]
  exact PolygonGluing.related_of_mem
    (e.mapPairing validQ pairing).identification
    (pairing_identification_mem validQ (e.mapPairing validQ pairing)) t
theorem preHomeomorph_related
    (e : SignedPresentationIso P Q) (validP : P.IsSurfaceValid)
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
theorem preHomeomorph_symm_pairing_source_point
    (e : SignedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (pairing : Q.BoundaryPairing) (t : unitInterval) :
    e.preHomeomorph.symm (pairing.identification.source.point t) =
      ((e.comapPairing validQ pairing).identification.source.point t) := by
  exact e.preHomeomorph_symm_occurrenceSide_point validQ pairing.source t
theorem preHomeomorph_symm_pairing_target_point
    (e : SignedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (pairing : Q.BoundaryPairing) (t : unitInterval) :
    e.preHomeomorph.symm (pairing.identification.target.point t) =
      ((e.comapPairing validQ pairing).identification.target.point t) := by
  exact e.preHomeomorph_symm_occurrenceSide_point validQ pairing.target t
theorem preHomeomorph_symm_pairing_parameter_point
    (e : SignedPresentationIso P Q) (validQ : Q.IsSurfaceValid)
    (pairing : Q.BoundaryPairing) (t : unitInterval) :
    e.preHomeomorph.symm
        (pairing.identification.target.point
          (pairing.identification.parameter t)) =
      (e.comapPairing validQ pairing).identification.target.point
        ((e.comapPairing validQ pairing).identification.parameter t) := by
  rw [e.preHomeomorph_symm_pairing_target_point]
  rfl
theorem preHomeomorph_symm_generator_related
    (e : SignedPresentationIso P Q) (validP : P.IsSurfaceValid)
    (validQ : Q.IsSurfaceValid) (pairing : Q.BoundaryPairing)
    (t : unitInterval) :
    P.PolygonalGluingRel validP
      (e.preHomeomorph.symm (pairing.identification.source.point t))
      (e.preHomeomorph.symm
        (pairing.identification.target.point
          (pairing.identification.parameter t))) := by
  rw [e.preHomeomorph_symm_pairing_source_point,
    e.preHomeomorph_symm_pairing_parameter_point]
  exact PolygonGluing.related_of_mem
    (e.comapPairing validQ pairing).identification
    (pairing_identification_mem validP (e.comapPairing validQ pairing)) t
theorem preHomeomorph_symm_related
    (e : SignedPresentationIso P Q) (validP : P.IsSurfaceValid)
    (validQ : Q.IsSurfaceValid) {x y : Q.PolygonalPreRealization}
    (hxy : Q.PolygonalGluingRel validQ x y) :
    P.PolygonalGluingRel validP (e.preHomeomorph.symm x)
      (e.preHomeomorph.symm y) := by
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
    (e : SignedPresentationIso P Q) (validP : P.IsSurfaceValid)
    (validQ : Q.IsSurfaceValid) (x y : P.PolygonalPreRealization) :
    P.PolygonalGluingRel validP x y ↔
      Q.PolygonalGluingRel validQ (e.preHomeomorph x) (e.preHomeomorph y) := by
  constructor
  · exact e.preHomeomorph_related validP validQ
  · intro hxy
    simpa only [e.preHomeomorph.symm_apply_apply] using
      e.preHomeomorph_symm_related validP validQ hxy
noncomputable def realizationHomeomorph
    (e : SignedPresentationIso P Q) (validP : P.IsSurfaceValid)
    (validQ : Q.IsSurfaceValid) :
    P.PolygonalRealization validP ≃ₜ Q.PolygonalRealization validQ :=
  PolygonGluing.realizationCongr e.preHomeomorph
    (e.preHomeomorph_related_iff validP validQ)
theorem polygonallyEquivalent
    (e : SignedPresentationIso P Q) (validP : P.IsSurfaceValid)
    (validQ : Q.IsSurfaceValid) :
    P.PolygonallyEquivalent Q validP validQ :=
  ⟨e.realizationHomeomorph validP validQ⟩
end FiniteCyclicPresentation.SignedPresentationIso
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ClassificationOfSurfaces.FiniteCyclicP1 -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace FiniteCyclicPresentation
open SurfaceCellComplex
namespace P1
def castSuccDart {n : ℕ} : SignedDart (Fin n) → SignedDart (Fin (n + 1))
  | .pos e => .pos e.castSucc
  | .neg e => .neg e.castSucc
@[simp]
theorem castSuccDart_pos {n : ℕ} (e : Fin n) :
    castSuccDart (.pos e) = .pos e.castSucc :=
  rfl
@[simp]
theorem castSuccDart_neg {n : ℕ} (e : Fin n) :
    castSuccDart (.neg e) = .neg e.castSucc :=
  rfl
def freshEdge (n : ℕ) : Fin (n + 1) :=
  Fin.last n
def firstSubedge {n : ℕ} (a : Fin n) : Fin (n + 1) :=
  a.castSucc
theorem firstSubedge_ne_freshEdge {n : ℕ} (a : Fin n) :
    firstSubedge a ≠ freshEdge n :=
  Fin.castSucc_ne_last a
def expandDart {n : ℕ} (a : Fin n) :
    SignedDart (Fin n) → List (SignedDart (Fin (n + 1)))
  | .pos e =>
      if e = a then
        [.pos (firstSubedge a), .pos (freshEdge n)]
      else
        [.pos e.castSucc]
  | .neg e =>
      if e = a then
        [.neg (freshEdge n), .neg (firstSubedge a)]
      else
        [.neg e.castSucc]
@[simp]
theorem expandDart_pos_self {n : ℕ} (a : Fin n) :
    expandDart a (.pos a) = [.pos (firstSubedge a), .pos (freshEdge n)] := by
  simp [expandDart]
@[simp]
theorem expandDart_neg_self {n : ℕ} (a : Fin n) :
    expandDart a (.neg a) = [.neg (freshEdge n), .neg (firstSubedge a)] := by
  simp [expandDart]
def contractDart {n : ℕ} :
    SignedDart (Fin (n + 1)) → Option (SignedDart (Fin n))
  | .pos e => Fin.lastCases none (fun b ↦ some (.pos b)) e
  | .neg e => Fin.lastCases none (fun b ↦ some (.neg b)) e
def expandWord {n : ℕ} (a : Fin n) (word : List (SignedDart (Fin n))) :
    List (SignedDart (Fin (n + 1))) :=
  word.flatMap (expandDart a)
def contractWord {n : ℕ} (word : List (SignedDart (Fin (n + 1)))) :
    List (SignedDart (Fin n)) :=
  word.filterMap contractDart
@[simp]
theorem expandWord_nil {n : ℕ} (a : Fin n) :
    expandWord a [] = [] :=
  rfl
@[simp]
theorem expandWord_cons {n : ℕ} (a : Fin n) (d : SignedDart (Fin n))
    (word : List (SignedDart (Fin n))) :
    expandWord a (d :: word) = expandDart a d ++ expandWord a word :=
  rfl
@[simp]
theorem expandWord_append {n : ℕ} (a : Fin n)
    (left right : List (SignedDart (Fin n))) :
    expandWord a (left ++ right) = expandWord a left ++ expandWord a right := by
  simp [expandWord]
@[simp]
theorem contractWord_nil {n : ℕ} :
    contractWord ([] : List (SignedDart (Fin (n + 1)))) = [] :=
  rfl
@[simp]
theorem contractWord_append {n : ℕ}
    (left right : List (SignedDart (Fin (n + 1)))) :
    contractWord (left ++ right) = contractWord left ++ contractWord right := by
  simp [contractWord]
@[simp]
theorem contractWord_expandDart {n : ℕ} (a : Fin n)
    (d : SignedDart (Fin n)) :
    contractWord (expandDart a d) = [d] := by
  cases d with
  | pos e =>
      by_cases h : e = a
      · subst e
        simp [contractWord, contractDart, firstSubedge, freshEdge]
      · simp [contractWord, contractDart, expandDart, h]
  | neg e =>
      by_cases h : e = a
      · subst e
        simp [contractWord, contractDart, firstSubedge, freshEdge]
      · simp [contractWord, contractDart, expandDart, h]
@[simp]
theorem contractWord_expandWord {n : ℕ} (a : Fin n)
    (word : List (SignedDart (Fin n))) :
    contractWord (expandWord a word) = word := by
  induction word with
  | nil => rfl
  | cons d word ih =>
      rw [expandWord_cons, contractWord_append, contractWord_expandDart, ih]
      rfl
@[simp]
theorem expandWord_eq_nil_iff {n : ℕ} (a : Fin n)
    (word : List (SignedDart (Fin n))) :
    expandWord a word = [] ↔ word = [] := by
  constructor
  · intro h
    have hcontract := congrArg contractWord h
    simpa only [contractWord_expandWord, contractWord_nil] using hcontract
  · rintro rfl
    rfl
theorem expandWord_isRotated {n : ℕ} {a : Fin n}
    {left right : List (SignedDart (Fin n))}
    (h : left.IsRotated right) :
    (expandWord a left).IsRotated (expandWord a right) := by
  rcases h with ⟨k, rfl⟩
  let m := k % left.length
  have hleft : left = left.take m ++ left.drop m :=
    (List.take_append_drop m left).symm
  have hrotate : left.rotate k = left.drop m ++ left.take m := by
    simpa only [m] using
      (List.rotate_eq_drop_append_take_mod (l := left) (n := k))
  calc
    expandWord a left ~r expandWord a (left.drop m ++ left.take m) := by
      have hexpand :=
        congrArg (expandWord a) hleft
      rw [hexpand]
      simp only [expandWord_append]
      exact List.isRotated_append
    _ = expandWord a (left.rotate k) := congrArg (expandWord a) hrotate.symm
theorem contractWord_isRotated {n : ℕ}
    {left right : List (SignedDart (Fin (n + 1)))}
    (h : left.IsRotated right) :
    (contractWord left).IsRotated (contractWord right) := by
  rcases h with ⟨k, rfl⟩
  let m := k % left.length
  have hleft : left = left.take m ++ left.drop m :=
    (List.take_append_drop m left).symm
  have hrotate : left.rotate k = left.drop m ++ left.take m := by
    simpa only [m] using
      (List.rotate_eq_drop_append_take_mod (l := left) (n := k))
  calc
    contractWord left ~r contractWord (left.drop m ++ left.take m) := by
      have hcontract :=
        congrArg contractWord hleft
      rw [hcontract]
      simp only [contractWord_append]
      exact List.isRotated_append
    _ = contractWord (left.rotate k) := congrArg contractWord hrotate.symm
@[simp]
theorem expandWord_isRotated_iff {n : ℕ} (a : Fin n)
    (left right : List (SignedDart (Fin n))) :
    (expandWord a left).IsRotated (expandWord a right) ↔
      left.IsRotated right := by
  constructor
  · intro h
    simpa only [contractWord_expandWord] using contractWord_isRotated h
  · exact expandWord_isRotated
theorem count_expandWord_castSucc {n : ℕ} (a e : Fin n)
    (word : List (SignedDart (Fin n))) :
    (word.map edgeOfDart).count e =
      ((expandWord a word).map edgeOfDart).count e.castSucc := by
  induction word with
  | nil => simp
  | cons d word ih =>
      cases d with
      | pos b =>
          by_cases h : b = a
          · subst b
            have hlast : Fin.last n ≠ e.castSucc :=
              Ne.symm (Fin.castSucc_ne_last e)
            simp [expandDart, ih, freshEdge, firstSubedge, edgeOfDart,
              List.count_cons, beq_iff_eq, hlast]
          · simp [expandDart, h, ih, edgeOfDart, List.count_cons, beq_iff_eq]
      | neg b =>
          by_cases h : b = a
          · subst b
            have hlast : Fin.last n ≠ e.castSucc :=
              Ne.symm (Fin.castSucc_ne_last e)
            simp [expandDart, ih, freshEdge, firstSubedge, edgeOfDart,
              List.count_cons, beq_iff_eq, hlast]
          · simp [expandDart, h, ih, edgeOfDart, List.count_cons, beq_iff_eq]
theorem count_expandWord_freshEdge {n : ℕ} (a : Fin n)
    (word : List (SignedDart (Fin n))) :
    (word.map edgeOfDart).count a =
      ((expandWord a word).map edgeOfDart).count (freshEdge n) := by
  induction word with
  | nil => simp
  | cons d word ih =>
      cases d with
      | pos b =>
          by_cases h : b = a
          · subst b
            simp [expandDart, ih, freshEdge, firstSubedge, edgeOfDart]
          · simp [expandDart, h, ih, freshEdge, edgeOfDart]
      | neg b =>
          by_cases h : b = a
          · subst b
            simp [expandDart, ih, freshEdge, firstSubedge, edgeOfDart]
          · simp [expandDart, h, ih, freshEdge, edgeOfDart]
def expand (P : FiniteCyclicPresentation) (a : P.Edge) :
    FiniteCyclicPresentation where
  edgeCount := P.edgeCount + 1
  faces := P.faces.map (expandWord a)
@[simp]
theorem expand_faces_length (P : FiniteCyclicPresentation) (a : P.Edge) :
    (expand P a).faces.length = P.faces.length := by
  simp [expand]
def faceEquiv (P : FiniteCyclicPresentation) (a : P.Edge) :
    P.Face ≃ (expand P a).Face :=
  finCongr (expand_faces_length P a).symm
@[simp]
theorem expand_boundary (P : FiniteCyclicPresentation) (a : P.Edge)
    (f : P.Face) :
    (expand P a).boundary (faceEquiv P a f) =
      expandWord a (P.boundary f) := by
  simp [boundary, List.get_eq_getElem, expand, faceEquiv] <;> rfl
theorem faceEdgeMultiplicity_expand_castSucc
    (P : FiniteCyclicPresentation) (a e : P.Edge) (f : P.Face) :
    P.faceEdgeMultiplicity f e =
      (expand P a).faceEdgeMultiplicity (faceEquiv P a f) e.castSucc := by
  simp only [faceEdgeMultiplicity, expand_boundary]
  exact count_expandWord_castSucc a e (P.boundary f)
theorem faceEdgeMultiplicity_expand_freshEdge
    (P : FiniteCyclicPresentation) (a : P.Edge) (f : P.Face) :
    P.faceEdgeMultiplicity f a =
      (expand P a).faceEdgeMultiplicity (faceEquiv P a f)
        (freshEdge P.edgeCount) := by
  simp only [faceEdgeMultiplicity, expand_boundary]
  exact count_expandWord_freshEdge a (P.boundary f)
theorem edgeMultiplicity_expand_castSucc
    (P : FiniteCyclicPresentation) (a e : P.Edge) :
    P.edgeMultiplicity e = (expand P a).edgeMultiplicity e.castSucc := by
  unfold edgeMultiplicity
  exact Fintype.sum_equiv (faceEquiv P a) _ _ fun f ↦
    faceEdgeMultiplicity_expand_castSucc P a e f
theorem edgeMultiplicity_expand_freshEdge
    (P : FiniteCyclicPresentation) (a : P.Edge) :
    P.edgeMultiplicity a =
      (expand P a).edgeMultiplicity (freshEdge P.edgeCount) := by
  unfold edgeMultiplicity
  exact Fintype.sum_equiv (faceEquiv P a) _ _ fun f ↦
    faceEdgeMultiplicity_expand_freshEdge P a f
theorem expand_isSurfaceValid
    (P : FiniteCyclicPresentation) (a : P.Edge) (h : P.IsSurfaceValid) :
    (expand P a).IsSurfaceValid := by
  refine ⟨(faceEquiv P a).nonempty_congr.mp h.1, ?_, ?_, ?_⟩
  · intro q hq
    let f := (faceEquiv P a).symm q
    have hboundary :
        (expand P a).boundary (faceEquiv P a f) =
          expandWord a (P.boundary f) :=
      expand_boundary P a f
    rw [(faceEquiv P a).apply_symm_apply] at hboundary
    have hexpanded : expandWord a (P.boundary f) = [] := by
      rw [← hboundary]
      exact hq
    exact h.2.1 f ((expandWord_eq_nil_iff a (P.boundary f)).mp hexpanded)
  · intro q r hqr
    let f := (faceEquiv P a).symm q
    let g := (faceEquiv P a).symm r
    have htargetBoundary :
        ((expand P a).boundary (faceEquiv P a f)).IsRotated
          ((expand P a).boundary (faceEquiv P a g)) := by
      have hq : faceEquiv P a f = q :=
        (faceEquiv P a).apply_symm_apply q
      have hr : faceEquiv P a g = r :=
        (faceEquiv P a).apply_symm_apply r
      rw [hq, hr]
      exact hqr
    rw [expand_boundary, expand_boundary] at htargetBoundary
    have htarget :
        (expandWord a (P.boundary f)).IsRotated
          (expandWord a (P.boundary g)) :=
      htargetBoundary
    have hsource :=
      (expandWord_isRotated_iff a (P.boundary f) (P.boundary g)).mp htarget
    have hfg := h.2.2.1 f g hsource
    calc
      q = faceEquiv P a f := ((faceEquiv P a).apply_symm_apply q).symm
      _ = faceEquiv P a g := congrArg (faceEquiv P a) hfg
      _ = r := (faceEquiv P a).apply_symm_apply r
  · intro e
    change Fin (P.edgeCount + 1) at e
    refine Fin.lastCases ?_ (fun b ↦ ?_) e
    · have hmultiplicity := h.2.2.2 a
      rw [edgeMultiplicity_expand_freshEdge P a] at hmultiplicity
      simpa only [freshEdge] using hmultiplicity
    · have hmultiplicity := h.2.2.2 b
      rw [edgeMultiplicity_expand_castSucc P a b] at hmultiplicity
      exact hmultiplicity
end P1
def P1Subdivision (P Q : FiniteCyclicPresentation) : Prop :=
  ∃ a : P.Edge, Nonempty (SignedPresentationIso (P1.expand P a) Q)
namespace P1Subdivision
theorem canonical (P : FiniteCyclicPresentation) (a : P.Edge) :
    P1Subdivision P (P1.expand P a) :=
  ⟨a, ⟨SignedPresentationIso.refl _⟩⟩
end P1Subdivision
end FiniteCyclicPresentation
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.FiniteCyclicMoves -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
namespace FiniteCyclicPresentation
namespace SubdivisionStep
end SubdivisionStep
namespace Subdivides
end Subdivides
namespace HasCommonSubdivision
end HasCommonSubdivision
namespace MoveEquivalent
end MoveEquivalent
namespace PolygonallyEquivalent
theorem trans {P Q R : FiniteCyclicPresentation}
    {validP : P.IsSurfaceValid} {validQ : Q.IsSurfaceValid}
    {validR : R.IsSurfaceValid}
    (hPQ : P.PolygonallyEquivalent Q validP validQ)
    (hQR : Q.PolygonallyEquivalent R validQ validR) :
    P.PolygonallyEquivalent R validP validR := by
  rcases hPQ with ⟨ePQ⟩
  rcases hQR with ⟨eQR⟩
  exact ⟨ePQ.trans eQR⟩
end PolygonallyEquivalent
def P1Subdivision.PreservesPolygonalRealization : Prop :=
  ∀ {P Q : FiniteCyclicPresentation}, P1Subdivision P Q →
    ∀ (validP : P.IsSurfaceValid) (validQ : Q.IsSurfaceValid),
      P.PolygonallyEquivalent Q validP validQ
end FiniteCyclicPresentation
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ClassificationOfSurfaces.PolygonCellRadial -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
open Complex
namespace Circle
noncomputable def direction (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / ‖z‖, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_norm]
    exact div_self (norm_ne_zero_iff.mpr hz)⟩
@[simp]
theorem coe_direction (z : ℂ) (hz : z ≠ 0) :
    (direction z hz : ℂ) = z / ‖z‖ :=
  rfl
theorem continuous_direction :
    Continuous (fun w : {w : ℂ // w ≠ 0} =>
      direction (w : ℂ) w.property) := by
  apply continuous_induced_rng.2
  change Continuous (fun w : {w : ℂ // w ≠ 0} =>
    (w : ℂ) / ‖(w : ℂ)‖)
  have hnorm : Continuous (fun w : {w : ℂ // w ≠ 0} =>
      (‖(w : ℂ)‖ : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_subtype_val.norm
  exact continuous_subtype_val.div₀ hnorm fun w =>
    ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr w.property)
noncomputable def radialMap (h : Circle ≃ₜ Circle) (z : ℂ) : ℂ :=
  if hz : z = 0 then 0
  else (‖z‖ : ℂ) * (h (direction z hz) : ℂ)
@[simp]
theorem radialMap_zero (h : Circle ≃ₜ Circle) :
    radialMap h 0 = 0 := by
  simp [radialMap]
theorem radialMap_of_ne (h : Circle ≃ₜ Circle) {z : ℂ} (hz : z ≠ 0) :
    radialMap h z = (‖z‖ : ℂ) * (h (direction z hz) : ℂ) := by
  simp [radialMap, hz]
@[simp]
theorem norm_radialMap (h : Circle ≃ₜ Circle) (z : ℂ) :
    ‖radialMap h z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · subst z
    simp
  · rw [radialMap_of_ne h hz, norm_mul, Circle.norm_coe]
    simp
theorem radialMap_ne_zero (h : Circle ≃ₜ Circle) {z : ℂ} (hz : z ≠ 0) :
    radialMap h z ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_radialMap]
  exact norm_ne_zero_iff.mpr hz
theorem direction_radialMap (h : Circle ≃ₜ Circle) {z : ℂ} (hz : z ≠ 0) :
    direction (radialMap h z) (radialMap_ne_zero h hz) =
      h (direction z hz) := by
  apply Subtype.ext
  rw [coe_direction, radialMap_of_ne h hz]
  simp only [norm_mul, Circle.norm_coe, mul_one, norm_real,
    Real.norm_eq_abs, abs_norm]
  field_simp [norm_ne_zero_iff.mpr hz]
theorem radialMap_symm_apply (h : Circle ≃ₜ Circle) (z : ℂ) :
    radialMap h.symm (radialMap h z) = z := by
  by_cases hz : z = 0
  · subst z
    simp
  · rw [radialMap_of_ne h.symm (radialMap_ne_zero h hz),
      direction_radialMap h hz, h.symm_apply_apply, norm_radialMap,
      coe_direction]
    field_simp [norm_ne_zero_iff.mpr hz]
theorem continuousAt_radialMap_zero (h : Circle ≃ₜ Circle) :
    ContinuousAt (radialMap h) 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro z hz
  rw [radialMap_zero, dist_zero_right, norm_radialMap,
    ← dist_zero_right]
  exact hz
theorem continuousAt_radialMap_of_ne (h : Circle ≃ₜ Circle)
    {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (radialMap h) z := by
  have hrestrict :
      Continuous (fun w : {w : ℂ // w ≠ 0} => radialMap h w) := by
    have heq :
        (fun w : {w : ℂ // w ≠ 0} => radialMap h w) =
          fun w : {w : ℂ // w ≠ 0} => (‖(w : ℂ)‖ : ℂ) *
            (h (direction (w : ℂ) w.property) : ℂ) := by
      funext w
      exact radialMap_of_ne h w.property
    rw [heq]
    have hnorm : Continuous (fun w : {w : ℂ // w ≠ 0} =>
        (‖(w : ℂ)‖ : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_subtype_val.norm
    exact hnorm.mul
      (continuous_subtype_val.comp
        (h.continuous.comp continuous_direction))
  have hOn : ContinuousOn (radialMap h) ({0}ᶜ : Set ℂ) := by
    rw [continuousOn_iff_continuous_restrict]
    exact hrestrict
  exact (hOn z hz).continuousAt (isOpen_compl_singleton.mem_nhds hz)
theorem continuous_radialMap (h : Circle ≃ₜ Circle) :
    Continuous (radialMap h) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    exact continuousAt_radialMap_zero h
  · exact continuousAt_radialMap_of_ne h hz
@[simp]
theorem radialMap_coe (h : Circle ≃ₜ Circle) (z : Circle) :
    radialMap h (z : ℂ) = (h z : ℂ) := by
  rw [radialMap_of_ne h z.coe_ne_zero, z.norm_coe]
  have hdirection : direction (z : ℂ) z.coe_ne_zero = z := by
    apply Circle.ext
    rw [coe_direction, z.norm_coe]
    simp
  rw [hdirection]
  simp
end Circle
namespace PolygonCell
noncomputable def radialHomeomorph {n m : ℕ} (h : Circle ≃ₜ Circle) :
    PolygonCell n ≃ₜ PolygonCell m where
  toFun z := ⟨Circle.radialMap h z.val, by
    rw [Metric.mem_closedBall, dist_zero_right, Circle.norm_radialMap]
    simpa only [Metric.mem_closedBall, dist_zero_right] using z.property⟩
  invFun z := ⟨Circle.radialMap h.symm z.val, by
    rw [Metric.mem_closedBall, dist_zero_right, Circle.norm_radialMap]
    simpa only [Metric.mem_closedBall, dist_zero_right] using z.property⟩
  left_inv := by
    intro z
    apply PolygonCell.ext
    exact Circle.radialMap_symm_apply h z.val
  right_inv := by
    intro z
    apply PolygonCell.ext
    exact Circle.radialMap_symm_apply h.symm z.val
  continuous_toFun := by
    apply continuous_induced_rng.2
    exact Circle.continuous_radialMap h |>.comp PolygonCell.continuous_val
  continuous_invFun := by
    apply continuous_induced_rng.2
    exact Circle.continuous_radialMap h.symm |>.comp PolygonCell.continuous_val
@[simp]
theorem radialHomeomorph_apply_val {n m : ℕ} (h : Circle ≃ₜ Circle)
    (z : PolygonCell n) :
    (radialHomeomorph (n := n) (m := m) h z).val =
      Circle.radialMap h z.val :=
  rfl
@[simp]
theorem radialHomeomorph_ofCircle {n m : ℕ} (h : Circle ≃ₜ Circle)
    (z : Circle) :
    radialHomeomorph h (ofCircle n z) = ofCircle m (h z) := by
  apply PolygonCell.ext
  exact Circle.radialMap_coe h z
end PolygonCell
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ClassificationOfSurfaces.WeightedCircle -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
namespace WeightedCircle
noncomputable def stretch : List ℕ → ℝ → ℝ
  | [], _ => 0
  | w :: weights, x =>
      if x ≤ 1 then w * x else w + stretch weights (x - 1)
noncomputable def unstretch : List ℕ → ℝ → ℝ
  | [], _ => 0
  | w :: weights, y =>
      if y ≤ w then y / w else 1 + unstretch weights (y - w)
def Positive (weights : List ℕ) : Prop :=
  ∀ w ∈ weights, 0 < w
theorem Positive.head {w : ℕ} {weights : List ℕ}
    (h : Positive (w :: weights)) : 0 < w :=
  h w (by simp)
theorem Positive.tail {w : ℕ} {weights : List ℕ}
    (h : Positive (w :: weights)) : Positive weights := by
  intro v hv
  exact h v (by simp [hv])
theorem sum_take_lt_sum {weights : List ℕ} (h : Positive weights)
    (i : Fin weights.length) :
    (weights.take i).sum < weights.sum := by
  induction weights with
  | nil => exact Fin.elim0 i
  | cons w weights ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [List.length_cons, Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.take_zero,
          List.sum_nil, List.sum_cons, add_pos_iff]
        exact Or.inl h.head
      · simpa [List.take_succ_cons] using Nat.add_lt_add_left (ih h.tail j) w
@[simp]
theorem stretch_nil (x : ℝ) : stretch [] x = 0 :=
  rfl
@[simp]
theorem unstretch_nil (y : ℝ) : unstretch [] y = 0 :=
  rfl
@[simp]
theorem stretch_zero (weights : List ℕ) : stretch weights 0 = 0 := by
  induction weights with
  | nil => rfl
  | cons w weights _ =>
      simp [stretch]
@[simp]
theorem unstretch_zero (weights : List ℕ) : unstretch weights 0 = 0 := by
  induction weights with
  | nil => rfl
  | cons w weights _ =>
      by_cases hw : w = 0
      · subst w
        simp [unstretch]
      · have hwpos : (0 : ℝ) < w := by exact_mod_cast Nat.pos_of_ne_zero hw
        simp [unstretch, hwpos.le]
@[simp]
theorem stretch_length (weights : List ℕ) :
    stretch weights weights.length = weights.sum := by
  induction weights with
  | nil => simp
  | cons w weights ih =>
      cases weights with
      | nil => simp [stretch]
      | cons v weights =>
          have hnot :
              ¬((↑((w :: v :: weights).length) : ℝ) ≤ 1) := by
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_le_iff_nonpos_left,
              not_le]
            positivity
          calc
            stretch (w :: v :: weights) (w :: v :: weights).length =
                (w : ℝ) +
                  stretch (v :: weights)
                    ((w :: v :: weights).length - 1) := by
              rw [stretch, if_neg hnot]
            _ = (w : ℝ) +
                  stretch (v :: weights) (v :: weights).length := by
              congr 2
              simp
            _ = (w : ℝ) + (v :: weights).sum := by rw [ih]
            _ = (w :: v :: weights).sum := by
              push_cast
              simp
theorem unstretch_sum (weights : List ℕ) (h : Positive weights) :
    unstretch weights weights.sum = weights.length := by
  induction weights with
  | nil => simp
  | cons w weights ih =>
      by_cases htail : weights = []
      · subst weights
        have hw := h.head
        simp [unstretch, hw.ne']
      · have hsumpos : 0 < weights.sum :=
          List.sum_pos weights h.tail htail
        have hnot : ¬((↑(w + weights.sum) : ℝ) ≤ w) := by
          intro hle
          have hlt : (w : ℝ) < (w + weights.sum : ℕ) := by
            exact_mod_cast Nat.lt_add_of_pos_right hsumpos
          linarith
        simp only [List.sum_cons, List.length_cons, unstretch, hnot, if_false]
        rw [show (↑(w + weights.sum) : ℝ) - w = weights.sum by
          push_cast
          ring]
        rw [ih h.tail]
        push_cast
        ring
theorem continuous_stretch (weights : List ℕ) :
    Continuous (stretch weights) := by
  induction weights with
  | nil => exact continuous_const
  | cons w weights ih =>
      change Continuous (fun x : ℝ =>
        if x ≤ 1 then (w : ℝ) * x
        else (w : ℝ) + stretch weights (x - 1))
      apply Continuous.if_le
        (continuous_const.mul continuous_id)
        (continuous_const.add (ih.comp (continuous_id.sub continuous_const)))
        continuous_id continuous_const
      intro x hx
      simp only [id_eq] at hx
      subst x
      simp
theorem continuous_unstretch (weights : List ℕ) (h : Positive weights) :
    Continuous (unstretch weights) := by
  induction weights with
  | nil => exact continuous_const
  | cons w weights ih =>
      change Continuous (fun y : ℝ =>
        if y ≤ w then y / (w : ℝ)
        else 1 + unstretch weights (y - w))
      apply Continuous.if_le
        (continuous_id.div_const _)
        (continuous_const.add
          ((ih h.tail).comp (continuous_id.sub continuous_const)))
        continuous_id continuous_const
      intro y hy
      simp only [id_eq] at hy
      subst y
      have hw : (w : ℝ) ≠ 0 := by exact_mod_cast h.head.ne'
      change (w : ℝ) / w = 1 + unstretch weights ((w : ℝ) - w)
      rw [div_self hw, sub_self, unstretch_zero]
      norm_num
theorem stretch_nonneg {weights : List ℕ} (h : Positive weights)
    {x : ℝ} (hx0 : 0 ≤ x) (hxlen : x ≤ weights.length) :
    0 ≤ stretch weights x := by
  induction weights generalizing x with
  | nil => simp
  | cons w weights ih =>
      by_cases hx : x ≤ 1
      · rw [stretch, if_pos hx]
        exact mul_nonneg (by exact_mod_cast h.head.le) hx0
      · rw [stretch, if_neg hx]
        have hx0' : 0 ≤ x - 1 := by linarith
        have hxlen' : x - 1 ≤ weights.length := by
          rw [sub_le_iff_le_add]
          simpa only [List.length_cons, Nat.cast_add, Nat.cast_one] using hxlen
        exact add_nonneg (by positivity)
          (ih h.tail hx0' hxlen')
theorem stretch_le_sum {weights : List ℕ} (h : Positive weights)
    {x : ℝ} (hx0 : 0 ≤ x) (hxlen : x ≤ weights.length) :
    stretch weights x ≤ weights.sum := by
  induction weights generalizing x with
  | nil => simp
  | cons w weights ih =>
      by_cases hx : x ≤ 1
      · rw [stretch, if_pos hx]
        have hw0 : (0 : ℝ) ≤ w := by positivity
        have hmul : (w : ℝ) * x ≤ w := by nlinarith
        rw [List.sum_cons, Nat.cast_add]
        exact hmul.trans
          (le_add_of_nonneg_right (Nat.cast_nonneg _))
      · rw [stretch, if_neg hx]
        have hx0' : 0 ≤ x - 1 := by linarith
        have hxlen' : x - 1 ≤ weights.length := by
          rw [sub_le_iff_le_add]
          simpa only [List.length_cons, Nat.cast_add, Nat.cast_one] using hxlen
        have htail := ih h.tail hx0' hxlen'
        rw [List.sum_cons, Nat.cast_add]
        linarith
theorem stretch_pos {weights : List ℕ} (h : Positive weights)
    {x : ℝ} (hx0 : 0 < x) (hxlen : x ≤ weights.length) :
    0 < stretch weights x := by
  cases weights with
  | nil =>
      simp at hxlen
      linarith
  | cons w weights =>
      by_cases hx : x ≤ 1
      · rw [stretch, if_pos hx]
        exact mul_pos (by exact_mod_cast h.head) hx0
      · rw [stretch, if_neg hx]
        have hx0' : 0 ≤ x - 1 := by linarith
        have hxlen' : x - 1 ≤ weights.length := by
          rw [sub_le_iff_le_add]
          simpa only [List.length_cons, Nat.cast_add, Nat.cast_one] using hxlen
        have htail :=
          stretch_nonneg h.tail hx0' hxlen'
        have hw : (0 : ℝ) < w := by exact_mod_cast h.head
        linarith
theorem unstretch_nonneg {weights : List ℕ} (h : Positive weights)
    {y : ℝ} (hy0 : 0 ≤ y) (hysum : y ≤ weights.sum) :
    0 ≤ unstretch weights y := by
  induction weights generalizing y with
  | nil => simp
  | cons w weights ih =>
      by_cases hy : y ≤ w
      · rw [unstretch, if_pos hy]
        exact div_nonneg hy0 (by exact_mod_cast h.head.le)
      · rw [unstretch, if_neg hy]
        have hy0' : 0 ≤ y - w := by linarith
        have hysum' : y - w ≤ weights.sum := by
          rw [sub_le_iff_le_add]
          simpa only [List.sum_cons, Nat.cast_add, add_comm] using hysum
        exact add_nonneg (by norm_num) (ih h.tail hy0' hysum')
theorem unstretch_le_length {weights : List ℕ} (h : Positive weights)
    {y : ℝ} (hy0 : 0 ≤ y) (hysum : y ≤ weights.sum) :
    unstretch weights y ≤ weights.length := by
  induction weights generalizing y with
  | nil => simp
  | cons w weights ih =>
      by_cases hy : y ≤ w
      · rw [unstretch, if_pos hy]
        have hw : (0 : ℝ) < w := by exact_mod_cast h.head
        have hdiv : y / (w : ℝ) ≤ 1 := (div_le_one hw).2 hy
        rw [List.length_cons]
        push_cast
        exact hdiv.trans (by
          have : (0 : ℝ) ≤ weights.length := by positivity
          linarith)
      · rw [unstretch, if_neg hy]
        have hy0' : 0 ≤ y - w := by linarith
        have hysum' : y - w ≤ weights.sum := by
          rw [sub_le_iff_le_add]
          simpa only [List.sum_cons, Nat.cast_add, add_comm] using hysum
        have htail := ih h.tail hy0' hysum'
        rw [List.length_cons]
        push_cast
        linarith
theorem unstretch_pos {weights : List ℕ} (h : Positive weights)
    {y : ℝ} (hy0 : 0 < y) (hysum : y ≤ weights.sum) :
    0 < unstretch weights y := by
  cases weights with
  | nil =>
      simp at hysum
      linarith
  | cons w weights =>
      by_cases hy : y ≤ w
      · rw [unstretch, if_pos hy]
        exact div_pos hy0 (by exact_mod_cast h.head)
      · rw [unstretch, if_neg hy]
        have hy0' : 0 ≤ y - w := by linarith
        have hysum' : y - w ≤ weights.sum := by
          rw [sub_le_iff_le_add]
          simpa only [List.sum_cons, Nat.cast_add, add_comm] using hysum
        have htail :=
          unstretch_nonneg h.tail hy0' hysum'
        linarith
theorem unstretch_stretch {weights : List ℕ} (h : Positive weights)
    {x : ℝ} (hx0 : 0 ≤ x) (hxlen : x ≤ weights.length) :
    unstretch weights (stretch weights x) = x := by
  induction weights generalizing x with
  | nil =>
      simp at hxlen
      simp [show x = 0 by linarith]
  | cons w weights ih =>
      by_cases hx : x ≤ 1
      · rw [stretch, if_pos hx]
        have hw : (0 : ℝ) < w := by exact_mod_cast h.head
        have hselect : (w : ℝ) * x ≤ w := by nlinarith
        rw [unstretch, if_pos hselect]
        exact (div_eq_iff hw.ne').2 (by ring)
      · rw [stretch, if_neg hx]
        have hx0' : 0 < x - 1 := by linarith
        have hxlen' : x - 1 ≤ weights.length := by
          rw [sub_le_iff_le_add]
          simpa only [List.length_cons, Nat.cast_add, Nat.cast_one] using hxlen
        have hstretchPos : 0 < stretch weights (x - 1) :=
          stretch_pos h.tail hx0' hxlen'
        have hselect :
            ¬((w : ℝ) + stretch weights (x - 1) ≤ w) := by
          linarith
        rw [unstretch, if_neg hselect]
        have ih' := ih h.tail hx0'.le hxlen'
        rw [show (w : ℝ) + stretch weights (x - 1) - w =
          stretch weights (x - 1) by ring]
        rw [ih']
        ring
theorem stretch_unstretch {weights : List ℕ} (h : Positive weights)
    {y : ℝ} (hy0 : 0 ≤ y) (hysum : y ≤ weights.sum) :
    stretch weights (unstretch weights y) = y := by
  induction weights generalizing y with
  | nil =>
      simp at hysum
      simp [show y = 0 by linarith]
  | cons w weights ih =>
      by_cases hy : y ≤ w
      · rw [unstretch, if_pos hy]
        have hw : (0 : ℝ) < w := by exact_mod_cast h.head
        have hselect : y / (w : ℝ) ≤ 1 := (div_le_one hw).2 hy
        rw [stretch, if_pos hselect]
        exact (mul_div_cancel₀ y hw.ne')
      · rw [unstretch, if_neg hy]
        have hy0' : 0 < y - w := by linarith
        have hysum' : y - w ≤ weights.sum := by
          rw [sub_le_iff_le_add]
          simpa only [List.sum_cons, Nat.cast_add, add_comm] using hysum
        have hunstretchPos : 0 < unstretch weights (y - w) :=
          unstretch_pos h.tail hy0' hysum'
        have hselect :
            ¬(1 + unstretch weights (y - w) ≤ 1) := by
          linarith
        rw [stretch, if_neg hselect]
        have ih' := ih h.tail hy0'.le hysum'
        rw [show 1 + unstretch weights (y - w) - 1 =
          unstretch weights (y - w) by ring]
        rw [ih']
        ring
noncomputable def intervalHomeomorph (weights : List ℕ) (h : Positive weights) :
    Set.Icc (0 : ℝ) (0 + weights.length) ≃ₜ
      Set.Icc (0 : ℝ) (0 + weights.sum) where
  toFun x :=
    ⟨stretch weights x,
      stretch_nonneg h x.property.1 (by simpa using x.property.2),
      by
        simpa using
          stretch_le_sum h x.property.1 (by simpa using x.property.2)⟩
  invFun y :=
    ⟨unstretch weights y,
      unstretch_nonneg h y.property.1 (by simpa using y.property.2),
      by
        simpa using
          unstretch_le_length h y.property.1 (by simpa using y.property.2)⟩
  left_inv := by
    intro x
    apply Subtype.ext
    exact unstretch_stretch h x.property.1 (by simpa using x.property.2)
  right_inv := by
    intro y
    apply Subtype.ext
    exact stretch_unstretch h y.property.1 (by simpa using y.property.2)
  continuous_toFun := by
    apply continuous_induced_rng.2
    exact (continuous_stretch weights).comp continuous_subtype_val
  continuous_invFun := by
    apply continuous_induced_rng.2
    exact (continuous_unstretch weights h).comp continuous_subtype_val
@[simp]
theorem intervalHomeomorph_apply_val (weights : List ℕ) (h : Positive weights)
    (x : Set.Icc (0 : ℝ) (0 + weights.length)) :
    (intervalHomeomorph weights h x).val = stretch weights x :=
  rfl
@[simp]
theorem intervalHomeomorph_zero (weights : List ℕ) (h : Positive weights) :
    intervalHomeomorph weights h
        ⟨0, by simp⟩ =
      (⟨0, by constructor <;> positivity⟩ :
        Set.Icc (0 : ℝ) (0 + weights.sum)) := by
  apply Subtype.ext
  exact stretch_zero weights
theorem intervalHomeomorph_length (weights : List ℕ) (h : Positive weights) :
    intervalHomeomorph weights h
        ⟨0 + weights.length, by simp⟩ =
      (⟨0 + weights.sum, ⟨by positivity, le_rfl⟩⟩ :
        Set.Icc (0 : ℝ) (0 + weights.sum)) := by
  apply Subtype.ext
  rw [intervalHomeomorph_apply_val]
  simpa only [zero_add] using stretch_length weights
theorem intervalHomeomorph_endpointIdent_iff
    (weights : List ℕ) (h : Positive weights)
    [Fact (0 < (weights.length : ℝ))]
    [Fact (0 < (weights.sum : ℝ))]
    (x y : Set.Icc (0 : ℝ) (0 + weights.length)) :
    AddCircle.EndpointIdent (weights.length : ℝ) 0 x y ↔
      AddCircle.EndpointIdent (weights.sum : ℝ) 0
        (intervalHomeomorph weights h x)
        (intervalHomeomorph weights h y) := by
  constructor
  · intro hxy
    cases hxy
    rw [intervalHomeomorph_zero, intervalHomeomorph_length]
    exact AddCircle.EndpointIdent.mk
  · intro hxy
    generalize hximage :
      intervalHomeomorph weights h x = ximage at hxy
    generalize hyimage :
      intervalHomeomorph weights h y = yimage at hxy
    cases hxy
    have hx :
        x = (⟨0, by simp⟩ :
          Set.Icc (0 : ℝ) (0 + weights.length)) := by
      apply (intervalHomeomorph weights h).injective
      rw [hximage, intervalHomeomorph_zero]
    have hy :
        y = (⟨0 + weights.length, by simp⟩ :
          Set.Icc (0 : ℝ) (0 + weights.length)) := by
      apply (intervalHomeomorph weights h).injective
      rw [hyimage, intervalHomeomorph_length]
    subst x
    subst y
    exact AddCircle.EndpointIdent.mk
noncomputable def endpointQuotHomeomorph
    (weights : List ℕ) (h : Positive weights)
    [Fact (0 < (weights.length : ℝ))]
    [Fact (0 < (weights.sum : ℝ))] :
    Quot (AddCircle.EndpointIdent (weights.length : ℝ) 0) ≃ₜ
      Quot (AddCircle.EndpointIdent (weights.sum : ℝ) 0) where
  toFun :=
    Quot.lift
      (fun x => Quot.mk _ (intervalHomeomorph weights h x))
      fun x y hxy =>
        Quot.sound ((intervalHomeomorph_endpointIdent_iff weights h x y).mp hxy)
  invFun :=
    Quot.lift
      (fun y => Quot.mk _ ((intervalHomeomorph weights h).symm y))
      fun x y hxy => by
        apply Quot.sound
        apply (intervalHomeomorph_endpointIdent_iff weights h _ _).mpr
        simpa only [Homeomorph.apply_symm_apply] using hxy
  left_inv := by
    intro q
    induction q using Quot.inductionOn
    simp
  right_inv := by
    intro q
    induction q using Quot.inductionOn
    simp
  continuous_toFun :=
    continuous_quot_lift
      (fun x y hxy =>
        Quot.sound ((intervalHomeomorph_endpointIdent_iff weights h x y).mp hxy))
      (continuous_quot_mk.comp (intervalHomeomorph weights h).continuous)
  continuous_invFun :=
    continuous_quot_lift
      (fun x y hxy => by
        apply Quot.sound
        apply (intervalHomeomorph_endpointIdent_iff weights h _ _).mpr
        simpa only [Homeomorph.apply_symm_apply] using hxy)
      (continuous_quot_mk.comp (intervalHomeomorph weights h).symm.continuous)
noncomputable def addCircleHomeomorph
    (weights : List ℕ) (h : Positive weights) (hne : weights ≠ []) :
    AddCircle (weights.length : ℝ) ≃ₜ AddCircle (weights.sum : ℝ) := by
  letI : Fact (0 < (weights.length : ℝ)) :=
    ⟨by exact_mod_cast List.length_pos_of_ne_nil hne⟩
  letI : Fact (0 < (weights.sum : ℝ)) :=
    ⟨by exact_mod_cast List.sum_pos weights h hne⟩
  exact
    (AddCircle.homeoIccQuot (weights.length : ℝ) 0).trans
      ((endpointQuotHomeomorph weights h).trans
        (AddCircle.homeoIccQuot (weights.sum : ℝ) 0).symm)
noncomputable def circleHomeomorph
    (weights : List ℕ) (h : Positive weights) (hne : weights ≠ []) :
    Circle ≃ₜ Circle := by
  have hlength : (weights.length : ℝ) ≠ 0 := by
    exact_mod_cast (List.length_pos_of_ne_nil hne).ne'
  have hsum : (weights.sum : ℝ) ≠ 0 := by
    exact_mod_cast (List.sum_pos weights h hne).ne'
  exact
    (AddCircle.homeomorphCircle hlength).symm |>.trans
      ((addCircleHomeomorph weights h hne).trans
        (AddCircle.homeomorphCircle hsum))
theorem addCircleHomeomorph_apply_of_mem_Ico
    (weights : List ℕ) (h : Positive weights) (hne : weights ≠ [])
    (x : ℝ) (hx : x ∈ Set.Ico 0 (weights.length : ℝ)) :
    addCircleHomeomorph weights h hne
        (x : AddCircle (weights.length : ℝ)) =
      (stretch weights x : AddCircle (weights.sum : ℝ)) := by
  letI : Fact (0 < (weights.length : ℝ)) :=
    ⟨by exact_mod_cast List.length_pos_of_ne_nil hne⟩
  letI : Fact (0 < (weights.sum : ℝ)) :=
    ⟨by exact_mod_cast List.sum_pos weights h hne⟩
  unfold addCircleHomeomorph
  simp only [Homeomorph.trans_apply]
  have hsource :
      (AddCircle.homeoIccQuot (weights.length : ℝ) 0)
          (x : AddCircle (weights.length : ℝ)) =
        Quot.mk _ ⟨x, hx.1, by simpa using hx.2.le⟩ := by
    change Quot.mk _
      (Set.inclusion Set.Ico_subset_Icc_self
        (AddCircle.equivIco (weights.length : ℝ) 0
          (x : AddCircle (weights.length : ℝ)))) = _
    rw [AddCircle.equivIco, QuotientAddGroup.equivIcoMod_coe]
    apply congrArg (Quot.mk _)
    apply Subtype.ext
    exact (toIcoMod_eq_self (Fact.out : 0 < (weights.length : ℝ))).2
      (by simpa only [zero_add] using hx)
  rw [hsource]
  rfl
theorem circleHomeomorph_exp_of_mem_Ico
    (weights : List ℕ) (h : Positive weights) (hne : weights ≠ [])
    (x : ℝ) (hx : x ∈ Set.Ico 0 (weights.length : ℝ)) :
    circleHomeomorph weights h hne
        (Circle.exp (2 * Real.pi / weights.length * x)) =
      Circle.exp (2 * Real.pi / weights.sum * stretch weights x) := by
  have hlength : (weights.length : ℝ) ≠ 0 := by
    exact_mod_cast (List.length_pos_of_ne_nil hne).ne'
  have hsum : (weights.sum : ℝ) ≠ 0 := by
    exact_mod_cast (List.sum_pos weights h hne).ne'
  rw [show Circle.exp (2 * Real.pi / weights.length * x) =
      AddCircle.homeomorphCircle hlength
        (x : AddCircle (weights.length : ℝ)) by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]]
  unfold circleHomeomorph
  simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  rw [addCircleHomeomorph_apply_of_mem_Ico weights h hne x hx]
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
theorem stretch_index_add
    (weights : List ℕ) (i : Fin weights.length) (t : unitInterval) :
    stretch weights ((i : ℝ) + t) =
      (weights.take i).sum + weights.get i * (t : ℝ) := by
  induction weights with
  | nil => exact Fin.elim0 i
  | cons w weights ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.val_zero, Nat.cast_zero, zero_add, List.take_zero,
          List.sum_nil, List.get_cons_zero]
        rw [stretch, if_pos t.property.2]
      · by_cases hboundary :
          ((Fin.succ j : ℕ) : ℝ) + (t : ℝ) ≤ 1
        · have hjval : j.val = 0 := by
            have ht : (0 : ℝ) ≤ t := t.property.1
            have hjle : (j : ℝ) ≤ 0 := by
              change ((j.val + 1 : ℕ) : ℝ) + (t : ℝ) ≤ 1 at hboundary
              push_cast at hboundary
              linarith
            have hjleNat : j.val ≤ 0 := by exact_mod_cast hjle
            omega
          have ht0 : (t : ℝ) = 0 := by
            apply le_antisymm
            · simpa [Fin.succ, hjval] using hboundary
            · exact t.property.1
          rw [stretch, if_pos hboundary]
          simp [List.take_succ_cons, hjval, ht0]
        · rw [stretch, if_neg hboundary]
          have harg :
              (((Fin.succ j : ℕ) : ℝ) + (t : ℝ) - 1) =
                (j : ℝ) + t := by
            change ((j.val + 1 : ℕ) : ℝ) + (t : ℝ) - 1 =
              (j.val : ℝ) + t
            push_cast
            ring
          rw [harg, ih]
          simp [List.take_succ_cons]
          ring
theorem circleHomeomorph_exp_index_add
    (weights : List ℕ) (h : Positive weights) (hne : weights ≠ [])
    (i : Fin weights.length) (t : unitInterval)
    (hnotLastEndpoint :
      ((i : ℝ) + (t : ℝ)) < weights.length) :
    circleHomeomorph weights h hne
        (Circle.exp
          (2 * Real.pi / weights.length * ((i : ℝ) + (t : ℝ)))) =
      Circle.exp
        (2 * Real.pi / weights.sum *
          ((weights.take i).sum + weights.get i * (t : ℝ))) := by
  rw [circleHomeomorph_exp_of_mem_Ico weights h hne]
  · rw [stretch_index_add]
  · exact
      ⟨add_nonneg (Nat.cast_nonneg _) t.property.1,
        hnotLastEndpoint⟩
theorem circleHomeomorph_exp_index_add'
    (weights : List ℕ) (h : Positive weights) (hne : weights ≠ [])
    (i : Fin weights.length) (t : unitInterval) :
    circleHomeomorph weights h hne
        (Circle.exp
          (2 * Real.pi / weights.length * ((i : ℝ) + (t : ℝ)))) =
      Circle.exp
        (2 * Real.pi / weights.sum *
          ((weights.take i).sum + weights.get i * (t : ℝ))) := by
  by_cases hnotLastEndpoint :
      ((i : ℝ) + (t : ℝ)) < weights.length
  · exact circleHomeomorph_exp_index_add weights h hne i t hnotLastEndpoint
  · have hle :
        ((i : ℝ) + (t : ℝ)) ≤ weights.length := by
      have hi : ((i : ℝ) + 1) ≤ weights.length := by
        exact_mod_cast i.isLt
      linarith [t.property.2]
    have hend :
        ((i : ℝ) + (t : ℝ)) = weights.length :=
      le_antisymm hle (le_of_not_gt hnotLastEndpoint)
    have hpref :
        ((weights.take i).sum : ℝ) +
            weights.get i * (t : ℝ) = weights.sum := by
      rw [← stretch_index_add weights i t, hend, stretch_length]
    have hsource :
        Circle.exp
            (2 * Real.pi / weights.length * (weights.length : ℝ)) =
          Circle.exp 0 := by
      apply Circle.exp_eq_exp.mpr
      refine ⟨1, ?_⟩
      have hlength : (weights.length : ℝ) ≠ 0 := by
        exact_mod_cast (List.length_pos_of_ne_nil hne).ne'
      field_simp [hlength]
      all_goals ring
    have htarget :
        Circle.exp
            (2 * Real.pi / weights.sum * (weights.sum : ℝ)) =
          Circle.exp 0 := by
      apply Circle.exp_eq_exp.mpr
      refine ⟨1, ?_⟩
      have hsum : (weights.sum : ℝ) ≠ 0 := by
        exact_mod_cast (List.sum_pos weights h hne).ne'
      field_simp [hsum]
      all_goals ring
    have hzero :
        circleHomeomorph weights h hne (Circle.exp 0) =
          Circle.exp 0 := by
      simpa only [mul_zero, stretch_zero] using
        circleHomeomorph_exp_of_mem_Ico weights h hne 0
          ⟨le_rfl, by
            exact_mod_cast List.length_pos_of_ne_nil hne⟩
    rw [hend, hpref, hsource, htarget, hzero]
end WeightedCircle
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ClassificationOfSurfaces.FiniteCyclicP1Realization -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
namespace FiniteCyclicPresentation
open SurfaceCellComplex
namespace P1
def dartWeight {n : ℕ} (a : Fin n) (d : SignedDart (Fin n)) : ℕ :=
  if edgeOfDart d = a then 2 else 1
def faceWeights (P : FiniteCyclicPresentation) (a : P.Edge) (f : P.Face) :
    List ℕ :=
  (P.boundary f).map (dartWeight a)
@[simp]
theorem faceWeights_length (P : FiniteCyclicPresentation) (a : P.Edge)
    (f : P.Face) :
    (faceWeights P a f).length = (P.boundary f).length := by
  simp [faceWeights]
theorem faceWeights_positive (P : FiniteCyclicPresentation) (a : P.Edge)
    (f : P.Face) :
    WeightedCircle.Positive (faceWeights P a f) := by
  intro w hw
  rcases List.mem_map.1 hw with ⟨d, _hd, rfl⟩
  simp only [dartWeight]
  split <;> norm_num
theorem faceWeights_ne_nil
    (P : FiniteCyclicPresentation) (a : P.Edge) (f : P.Face)
    (validP : P.IsSurfaceValid) :
    faceWeights P a f ≠ [] := by
  simpa [faceWeights] using validP.2.1 f
@[simp]
theorem length_expandDart_eq_dartWeight {n : ℕ} (a : Fin n)
    (d : SignedDart (Fin n)) :
    (expandDart a d).length = dartWeight a d := by
  cases d with
  | pos e =>
      by_cases h : e = a
      · subst e
        simp [expandDart, dartWeight, edgeOfDart]
      · simp [expandDart, dartWeight, edgeOfDart, h]
  | neg e =>
      by_cases h : e = a
      · subst e
        simp [expandDart, dartWeight, edgeOfDart]
      · simp [expandDart, dartWeight, edgeOfDart, h]
theorem expandWord_length_eq_sum_map_dartWeight {n : ℕ} (a : Fin n)
    (word : List (SignedDart (Fin n))) :
    (expandWord a word).length = (word.map (dartWeight a)).sum := by
  induction word with
  | nil => rfl
  | cons d word ih =>
      simp [expandWord, length_expandDart_eq_dartWeight]
theorem expandWord_length_eq_sum_faceWeights
    (P : FiniteCyclicPresentation) (a : P.Edge) (f : P.Face) :
    (expandWord a (P.boundary f)).length = (faceWeights P a f).sum := by
  exact expandWord_length_eq_sum_map_dartWeight a (P.boundary f)
theorem faceWeights_sum
    (P : FiniteCyclicPresentation) (a : P.Edge) (f : P.Face) :
    (faceWeights P a f).sum =
      ((expand P a).boundary (faceEquiv P a f)).length := by
  calc
    (faceWeights P a f).sum =
        (expandWord a (P.boundary f)).length :=
      (expandWord_length_eq_sum_faceWeights P a f).symm
    _ = ((expand P a).boundary (faceEquiv P a f)).length := by
      exact congrArg List.length (expand_boundary P a f).symm
def expandedStartIndex
    (P : FiniteCyclicPresentation) (a : P.Edge) (f : P.Face)
    (i : Fin (P.boundary f).length) :
    Fin ((expand P a).boundary (faceEquiv P a f)).length :=
  ⟨((faceWeights P a f).take i).sum, by
    rw [← faceWeights_sum P a f]
    exact WeightedCircle.sum_take_lt_sum
      (faceWeights_positive P a f) (Fin.cast (faceWeights_length P a f).symm i)⟩
@[simp]
theorem expandedStartIndex_val
    (P : FiniteCyclicPresentation) (a : P.Edge) (f : P.Face)
    (i : Fin (P.boundary f).length) :
    (expandedStartIndex P a f i).val =
      ((faceWeights P a f).take i).sum :=
  rfl
@[simp]
theorem dartWeight_eq_two_iff {n : ℕ} (a : Fin n)
    (d : SignedDart (Fin n)) :
    dartWeight a d = 2 ↔ edgeOfDart d = a := by
  simp [dartWeight]
@[simp]
theorem dartWeight_eq_one_iff {n : ℕ} (a : Fin n)
    (d : SignedDart (Fin n)) :
    dartWeight a d = 1 ↔ edgeOfDart d ≠ a := by
  simp [dartWeight]
theorem expandWord_getElem?_expandedOffset {n : ℕ} (a : Fin n)
    (word : List (SignedDart (Fin n))) (i : Fin word.length)
    (k : ℕ) (hk : k < (expandDart a (word.get i)).length) :
    (expandWord a word)[
        ((word.map (dartWeight a)).take i).sum + k]? =
      (expandDart a (word.get i))[k]? := by
  induction word with
  | nil => exact Fin.elim0 i
  | cons d word ih =>
      induction i using Fin.cases with
      | zero =>
        simp only [List.map_cons, Fin.val_zero, List.take_zero, List.sum_nil,
          zero_add, expandWord_cons, List.get_eq_getElem, List.getElem_cons_zero]
        apply List.getElem?_append_left
        exact hk
      | succ j =>
        simp only [List.map_cons, Fin.val_succ, List.take_succ_cons,
          List.sum_cons, expandWord_cons, List.get_eq_getElem,
          List.getElem_cons_succ]
        rw [List.getElem?_append_right]
        · rw [length_expandDart_eq_dartWeight]
          simpa only [Nat.add_assoc, Nat.add_sub_cancel_left,
            List.get_eq_getElem] using ih j hk
        · rw [length_expandDart_eq_dartWeight]
          omega
theorem sum_take_add_get_le_sum {weights : List ℕ}
    (i : Fin weights.length) :
    (weights.take i).sum + weights.get i ≤ weights.sum := by
  have hsplit :=
    congrArg List.sum (List.take_append_drop (i.val + 1) weights)
  rw [List.sum_append, List.take_succ_eq_append_getElem i.isLt,
    List.sum_append] at hsplit
  simp only [List.sum_singleton] at hsplit
  have hget : weights[i.val] = weights.get i := rfl
  rw [hget] at hsplit
  omega
theorem sum_take_add_one_lt_sum_of_get_eq_two {weights : List ℕ}
    (i : Fin weights.length) (hget : weights.get i = 2) :
    (weights.take i).sum + 1 < weights.sum := by
  have hle := sum_take_add_get_le_sum i
  rw [hget] at hle
  omega
abbrev BlockPosition (weights : List ℕ) :=
  Σ i : Fin weights.length, Fin (weights.get i)
def blockPosition {weights : List ℕ} (p : BlockPosition weights) : ℕ :=
  (weights.take p.1).sum + p.2
@[simp] theorem blockPosition_injective (weights : List ℕ) :
    Function.Injective (@blockPosition weights) := by
  induction weights with
  | nil =>
      rintro ⟨i, _⟩
      exact Fin.elim0 i
  | cons w weights ih =>
      rintro ⟨i, k⟩ ⟨j, l⟩ heq
      induction i using Fin.cases with
      | zero =>
          induction j using Fin.cases with
          | zero =>
              have hkl : k = l := by
                apply Fin.ext
                simpa [blockPosition] using heq
              subst l
              rfl
          | succ j =>
              exfalso
              have hk : k.val < w := k.isLt
              simp only [blockPosition, Fin.val_zero, List.take_zero,
                List.sum_nil, zero_add, Fin.val_succ,
                List.take_succ_cons, List.sum_cons] at heq
              omega
      | succ i =>
          induction j using Fin.cases with
          | zero =>
              exfalso
              have hl : l.val < w := l.isLt
              simp only [blockPosition, Fin.val_zero, List.take_zero,
                List.sum_nil, zero_add, Fin.val_succ,
                List.take_succ_cons, List.sum_cons] at heq
              omega
          | succ j =>
              have htail :
                  blockPosition (weights := weights) ⟨i, k⟩ =
                    blockPosition (weights := weights) ⟨j, l⟩ := by
                simp only [blockPosition, Fin.val_succ,
                  List.take_succ_cons, List.sum_cons] at heq ⊢
                omega
              have hp := ih htail
              cases hp
              rfl
theorem faceWeights_get
    (P : FiniteCyclicPresentation) (a : P.Edge) (f : P.Face)
    (i : Fin (P.boundary f).length) :
    (faceWeights P a f).get
        (Fin.cast (faceWeights_length P a f).symm i) =
      dartWeight a ((P.boundary f).get i) := by
  simp [Fin.cast,Fin.rev,faceWeights]
def expandedOffsetIndex
    (P : FiniteCyclicPresentation) (a : P.Edge) (f : P.Face)
    (i : Fin (P.boundary f).length)
    (k : Fin (dartWeight a ((P.boundary f).get i))) :
    Fin ((expand P a).boundary (faceEquiv P a f)).length :=
  ⟨((faceWeights P a f).take i).sum + k, by
    rw [← faceWeights_sum P a f]
    let i' : Fin (faceWeights P a f).length :=
      Fin.cast (faceWeights_length P a f).symm i
    have hle := sum_take_add_get_le_sum i'
    have hget :
        (faceWeights P a f).get i' =
          dartWeight a ((P.boundary f).get i) := by
      exact faceWeights_get P a f i
    change
      ((faceWeights P a f).take i).sum +
          (faceWeights P a f).get i' ≤
        (faceWeights P a f).sum at hle
    rw [hget] at hle
    omega⟩
@[simp]
theorem expandedOffsetIndex_val
    (P : FiniteCyclicPresentation) (a : P.Edge) (f : P.Face)
    (i : Fin (P.boundary f).length)
    (k : Fin (dartWeight a ((P.boundary f).get i))) :
    (expandedOffsetIndex P a f i k).val =
      ((faceWeights P a f).take i).sum + k :=
  rfl
abbrev ExpandedSourcePosition
    (P : FiniteCyclicPresentation) (a : P.Edge) :=
  Σ o : P.BoundaryOccurrence, Fin (dartWeight a o.dart)
def expandedOccurrenceAt
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (p : ExpandedSourcePosition P a) :
    (expand P a).BoundaryOccurrence :=
  ⟨faceEquiv P a p.1.1,
    expandedOffsetIndex P a p.1.1 p.1.2 p.2⟩
theorem expandedOccurrenceAt_injective
    (P : FiniteCyclicPresentation) (a : P.Edge) :
    Function.Injective (expandedOccurrenceAt P a) := by
  rintro ⟨⟨f, i⟩, k⟩ ⟨⟨g, j⟩, l⟩ h
  have hface : f = g := by
    apply (faceEquiv P a).injective
    exact congrArg Sigma.fst h
  subst g
  have hlinear :
      ((faceWeights P a f).take i).sum + k =
        ((faceWeights P a f).take j).sum + l := by
    exact congrArg (fun o => o.2.val) h
  let i' : Fin (faceWeights P a f).length :=
    Fin.cast (faceWeights_length P a f).symm i
  let j' : Fin (faceWeights P a f).length :=
    Fin.cast (faceWeights_length P a f).symm j
  let k' : Fin ((faceWeights P a f).get i') :=
    Fin.cast (faceWeights_get P a f i).symm k
  let l' : Fin ((faceWeights P a f).get j') :=
    Fin.cast (faceWeights_get P a f j).symm l
  have hblock :
      blockPosition (weights := faceWeights P a f) ⟨i', k'⟩ =
        blockPosition (weights := faceWeights P a f) ⟨j', l'⟩ := by
    exact hlinear
  have hpair :=
    blockPosition_injective (faceWeights P a f) hblock
  have hij' : i' = j' := congrArg Sigma.fst hpair
  have hij : i = j := by
    apply Fin.ext
    have hvals := congrArg Fin.val hij'
    change i.val = j.val at hvals
    exact hvals
  subst j
  have hkl : k = l := by
    apply Fin.ext
    simpa using hlinear
  subst l
  rfl
theorem expandedOccurrenceAt_dart
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (p : ExpandedSourcePosition P a) :
    (expandedOccurrenceAt P a p).dart =
      (expandDart a p.1.dart).get
        (Fin.cast (length_expandDart_eq_dartWeight a p.1.dart).symm p.2) := by
  rcases p with ⟨⟨f, i⟩, k⟩
  let k' : Fin (expandDart a ((P.boundary f).get i)).length :=
    Fin.cast (length_expandDart_eq_dartWeight a _).symm k
  have hlookup :=
    expandWord_getElem?_expandedOffset a (P.boundary f) i k'
      k'.isLt
  have hstart :
      (((P.boundary f).map (dartWeight a)).take i).sum + k <
        (expandWord a (P.boundary f)).length := by
    rw [expandWord_length_eq_sum_faceWeights P a f]
    change
      ((faceWeights P a f).take i).sum + k <
        (faceWeights P a f).sum
    let i' : Fin (faceWeights P a f).length :=
      Fin.cast (faceWeights_length P a f).symm i
    have hle := sum_take_add_get_le_sum i'
    change
      ((faceWeights P a f).take i).sum +
          (faceWeights P a f).get i' ≤
        (faceWeights P a f).sum at hle
    have hget :
        (faceWeights P a f).get i' =
          dartWeight a ((P.boundary f).get i) := by
      exact faceWeights_get P a f i
    rw [hget] at hle
    have hk :
        k.val < dartWeight a ((P.boundary f).get i) :=
      k.isLt
    omega
  have hstart' :
      (((P.boundary f).map (dartWeight a)).take i).sum + k' <
        (expandWord a (P.boundary f)).length := by
    exact hstart
  rw [List.getElem?_eq_getElem hstart',
    List.getElem?_eq_getElem k'.isLt] at hlookup
  have hvalue := Option.some.inj hlookup
  simp only [expandedOccurrenceAt, BoundaryOccurrence.dart_mk]
  rw [List.get_of_eq (expand_boundary P a f)]
  exact hvalue
theorem isBoundaryEdge_expand_castSucc_iff
    (P : FiniteCyclicPresentation) (a e : P.Edge) :
    (expand P a).IsBoundaryEdge e.castSucc ↔
      P.IsBoundaryEdge e := by
  unfold IsBoundaryEdge
  rw [← edgeMultiplicity_expand_castSucc P a e]
theorem isBoundaryEdge_expand_freshEdge_iff
    (P : FiniteCyclicPresentation) (a : P.Edge) :
    (expand P a).IsBoundaryEdge (freshEdge P.edgeCount) ↔
      P.IsBoundaryEdge a := by
  unfold IsBoundaryEdge
  rw [← edgeMultiplicity_expand_freshEdge P a]
def expandedSubedge {n : ℕ} (a : Fin n) (d : SignedDart (Fin n))
    (k : Fin (dartWeight a d)) : Fin (n + 1) :=
  edgeOfDart
    ((expandDart a d).get
      (Fin.cast (length_expandDart_eq_dartWeight a d).symm k))
theorem isBoundaryEdge_expandedSubedge_iff
    (P : FiniteCyclicPresentation) (a : P.Edge) (d : P.Dart)
    (k : Fin (dartWeight a d)) :
    (expand P a).IsBoundaryEdge (expandedSubedge a d k) ↔
      P.IsBoundaryEdge (edgeOfDart d) := by
  cases d with
  | pos e =>
      by_cases he : e = a
      · subst e
        have hk : k.val < 2 := by
          simpa [dartWeight, edgeOfDart] using k.isLt
        interval_cases hkval : k.val <;>
          simp [Fin.cast,Fin.rev,expandedSubedge, expandDart, dartWeight, edgeOfDart,
            hkval, firstSubedge, isBoundaryEdge_expand_castSucc_iff,
            isBoundaryEdge_expand_freshEdge_iff]
      · have hk0 : k.val = 0 := by
          have hk : k.val < 1 := by
            simpa [dartWeight, edgeOfDart, he] using k.isLt
          omega
        simp [expandedSubedge, expandDart, dartWeight, edgeOfDart,
          he, hk0, isBoundaryEdge_expand_castSucc_iff]
  | neg e =>
      by_cases he : e = a
      · subst e
        have hk : k.val < 2 := by
          simpa [dartWeight, edgeOfDart] using k.isLt
        interval_cases hkval : k.val <;>
          simp [Fin.cast,Fin.rev,expandedSubedge, expandDart, dartWeight, edgeOfDart,
            hkval, firstSubedge, isBoundaryEdge_expand_castSucc_iff,
            isBoundaryEdge_expand_freshEdge_iff]
      · have hk0 : k.val = 0 := by
          have hk : k.val < 1 := by
            simpa [dartWeight, edgeOfDart, he] using k.isLt
          omega
        simp [expandedSubedge, expandDart, dartWeight, edgeOfDart,
          he, hk0, isBoundaryEdge_expand_castSucc_iff]
theorem expandedOccurrenceAt_not_boundary
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (p : ExpandedSourcePosition P a)
    (h : ¬P.IsBoundaryEdge p.1.edge) :
    ¬(expand P a).IsBoundaryEdge (expandedOccurrenceAt P a p).edge := by
  rw [BoundaryOccurrence.edge, expandedOccurrenceAt_dart]
  exact (isBoundaryEdge_expandedSubedge_iff P a p.1.dart p.2).not.mpr h
def zeroOffset {n : ℕ} (a : Fin n) (d : SignedDart (Fin n)) :
    Fin (dartWeight a d) :=
  ⟨0, by
    unfold dartWeight
    split <;> omega⟩
def oneOffset {n : ℕ} (a : Fin n) (d : SignedDart (Fin n))
    (hselected : edgeOfDart d = a) :
    Fin (dartWeight a d) :=
  ⟨1, by
    rw [(dartWeight_eq_two_iff a d).2 hselected]
    omega⟩
@[simp]
theorem dartWeight_flip {n : ℕ} (a : Fin n)
    (d : SignedDart (Fin n)) :
    dartWeight a d.flip = dartWeight a d := by
  cases d <;> simp [dartWeight, edgeOfDart, SignedDart.flip] <;> rfl
def expandedSubdart {n : ℕ} (a : Fin n) (d : SignedDart (Fin n))
    (k : Fin (dartWeight a d)) : SignedDart (Fin (n + 1)) :=
  (expandDart a d).get
    (Fin.cast (length_expandDart_eq_dartWeight a d).symm k)
def reverseOffset {n : ℕ} (a : Fin n) (d : SignedDart (Fin n))
    (k : Fin (dartWeight a d)) : Fin (dartWeight a d.flip) :=
  Fin.cast (dartWeight_flip a d).symm k.rev
theorem expandedSubdart_flip_reverseOffset {n : ℕ} (a : Fin n)
    (d : SignedDart (Fin n)) (k : Fin (dartWeight a d)) :
    expandedSubdart a d.flip (reverseOffset a d k) =
      (expandedSubdart a d k).flip := by
  cases d with
  | pos e =>
      by_cases he : e = a
      · subst e
        have hk : k.val < 2 := by
          simpa [dartWeight, edgeOfDart] using k.isLt
        interval_cases hkval : k.val <;>
          simp [Fin.cast,Fin.rev,expandedSubdart, reverseOffset, expandDart, dartWeight,
            edgeOfDart, hkval, SignedDart.flip]
      · have hk0 : k.val = 0 := by
          have hk : k.val < 1 := by
            simpa [dartWeight, edgeOfDart, he] using k.isLt
          omega
        simp [expandedSubdart, reverseOffset, expandDart, dartWeight,
          edgeOfDart, he, hk0, SignedDart.flip]
  | neg e =>
      by_cases he : e = a
      · subst e
        have hk : k.val < 2 := by
          simpa [dartWeight, edgeOfDart] using k.isLt
        interval_cases hkval : k.val <;>
          simp [Fin.cast,Fin.rev,expandedSubdart, reverseOffset, expandDart, dartWeight,
            edgeOfDart, hkval, SignedDart.flip]
      · have hk0 : k.val = 0 := by
          have hk : k.val < 1 := by
            simpa [dartWeight, edgeOfDart, he] using k.isLt
          omega
        simp [expandedSubdart, reverseOffset, expandDart, dartWeight,
          edgeOfDart, he, hk0, SignedDart.flip]
theorem BoundaryPairing.target_edge_eq_source_edge
    {P : FiniteCyclicPresentation} (pairing : P.BoundaryPairing) :
    pairing.target.edge = pairing.source.edge := by
  cases hdirection : pairing.direction with
  | same =>
      have hcompatible : pairing.target.dart = pairing.source.dart := by
        simpa only [hdirection] using pairing.compatible
      simp only [BoundaryOccurrence.edge, hcompatible]
  | opposite =>
      have hcompatible :
          pairing.target.dart = pairing.source.dart.flip := by
        simpa only [hdirection] using pairing.compatible
      simp only [BoundaryOccurrence.edge, hcompatible, edgeOfDart_flip]
theorem expandedOccurrenceAt_dart_eq_expandedSubdart
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (p : ExpandedSourcePosition P a) :
    (expandedOccurrenceAt P a p).dart =
      expandedSubdart a p.1.dart p.2 := by
  exact expandedOccurrenceAt_dart P a p
def samePairedOffset
    {P : FiniteCyclicPresentation} (a : P.Edge)
    (pairing : P.BoundaryPairing)
    (hcompatible : pairing.target.dart = pairing.source.dart)
    (k : Fin (dartWeight a pairing.source.dart)) :
    Fin (dartWeight a pairing.target.dart) :=
  Fin.cast (congrArg (dartWeight a) hcompatible.symm) k
def oppositePairedOffset
    {P : FiniteCyclicPresentation} (a : P.Edge)
    (pairing : P.BoundaryPairing)
    (hcompatible : pairing.target.dart = pairing.source.dart.flip)
    (k : Fin (dartWeight a pairing.source.dart)) :
    Fin (dartWeight a pairing.target.dart) :=
  Fin.cast (congrArg (dartWeight a) hcompatible.symm)
    (reverseOffset a pairing.source.dart k)
theorem expandedSubdart_cast_eq {n : ℕ} (a : Fin n)
    {d₁ d₂ : SignedDart (Fin n)} (h : d₂ = d₁)
    (k : Fin (dartWeight a d₁)) :
    expandedSubdart a d₂
        (Fin.cast (congrArg (dartWeight a) h.symm) k) =
      expandedSubdart a d₁ k := by
  subst d₂
  rfl
theorem expandedSubdart_cast_flip {n : ℕ} (a : Fin n)
    {d₁ d₂ : SignedDart (Fin n)} (h : d₂ = d₁.flip)
    (k : Fin (dartWeight a d₁)) :
    expandedSubdart a d₂
        (Fin.cast (congrArg (dartWeight a) h.symm)
          (reverseOffset a d₁ k)) =
      (expandedSubdart a d₁ k).flip := by
  subst d₂
  exact expandedSubdart_flip_reverseOffset a d₁ k
theorem expandedSubdart_samePairedOffset
    {P : FiniteCyclicPresentation} (a : P.Edge)
    (pairing : P.BoundaryPairing)
    (hcompatible : pairing.target.dart = pairing.source.dart)
    (k : Fin (dartWeight a pairing.source.dart)) :
    expandedSubdart a pairing.target.dart
        (samePairedOffset a pairing hcompatible k) =
      expandedSubdart a pairing.source.dart k := by
  exact expandedSubdart_cast_eq a hcompatible k
theorem expandedSubdart_oppositePairedOffset
    {P : FiniteCyclicPresentation} (a : P.Edge)
    (pairing : P.BoundaryPairing)
    (hcompatible : pairing.target.dart = pairing.source.dart.flip)
    (k : Fin (dartWeight a pairing.source.dart)) :
    expandedSubdart a pairing.target.dart
        (oppositePairedOffset a pairing hcompatible k) =
      (expandedSubdart a pairing.source.dart k).flip := by
  exact expandedSubdart_cast_flip a hcompatible k
noncomputable def expandedPairingSame
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (pairing : P.BoundaryPairing)
    (hcompatible : pairing.target.dart = pairing.source.dart)
    (k : Fin (dartWeight a pairing.source.dart)) :
    (expand P a).BoundaryPairing where
  source := expandedOccurrenceAt P a ⟨pairing.source, k⟩
  target :=
    expandedOccurrenceAt P a
      ⟨pairing.target, samePairedOffset a pairing hcompatible k⟩
  source_ne_target := by
    intro heq
    have hp :=
      expandedOccurrenceAt_injective P a heq
    exact pairing.source_ne_target (congrArg Sigma.fst hp)
  source_not_boundary :=
    expandedOccurrenceAt_not_boundary P a
      ⟨pairing.source, k⟩ pairing.source_not_boundary
  target_not_boundary :=
    expandedOccurrenceAt_not_boundary P a
      ⟨pairing.target, samePairedOffset a pairing hcompatible k⟩
      pairing.target_not_boundary
  direction := .same
  compatible := by
    rw [expandedOccurrenceAt_dart_eq_expandedSubdart,
      expandedOccurrenceAt_dart_eq_expandedSubdart]
    exact expandedSubdart_samePairedOffset a pairing hcompatible k
noncomputable def expandedPairingOpposite
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (pairing : P.BoundaryPairing)
    (hcompatible : pairing.target.dart = pairing.source.dart.flip)
    (k : Fin (dartWeight a pairing.source.dart)) :
    (expand P a).BoundaryPairing where
  source := expandedOccurrenceAt P a ⟨pairing.source, k⟩
  target :=
    expandedOccurrenceAt P a
      ⟨pairing.target, oppositePairedOffset a pairing hcompatible k⟩
  source_ne_target := by
    intro heq
    have hp :=
      expandedOccurrenceAt_injective P a heq
    exact pairing.source_ne_target (congrArg Sigma.fst hp)
  source_not_boundary :=
    expandedOccurrenceAt_not_boundary P a
      ⟨pairing.source, k⟩ pairing.source_not_boundary
  target_not_boundary :=
    expandedOccurrenceAt_not_boundary P a
      ⟨pairing.target, oppositePairedOffset a pairing hcompatible k⟩
      pairing.target_not_boundary
  direction := .opposite
  compatible := by
    rw [expandedOccurrenceAt_dart_eq_expandedSubdart,
      expandedOccurrenceAt_dart_eq_expandedSubdart]
    exact expandedSubdart_oppositePairedOffset a pairing hcompatible k
def secondExpandedIndex
    (P : FiniteCyclicPresentation) (a : P.Edge) (f : P.Face)
    (i : Fin (P.boundary f).length)
    (hselected : edgeOfDart ((P.boundary f).get i) = a) :
    Fin ((expand P a).boundary (faceEquiv P a f)).length :=
  ⟨((faceWeights P a f).take i).sum + 1, by
    rw [← faceWeights_sum P a f]
    let i' : Fin (faceWeights P a f).length :=
      Fin.cast (faceWeights_length P a f).symm i
    have hget : (faceWeights P a f).get i' = 2 := by
      simpa [Fin.cast,Fin.rev,i', faceWeights] using hselected
    exact sum_take_add_one_lt_sum_of_get_eq_two i' hget⟩
@[simp]
theorem secondExpandedIndex_val
    (P : FiniteCyclicPresentation) (a : P.Edge) (f : P.Face)
    (i : Fin (P.boundary f).length)
    (hselected : edgeOfDart ((P.boundary f).get i) = a) :
    (secondExpandedIndex P a f i hselected).val =
      ((faceWeights P a f).take i).sum + 1 :=
  rfl
noncomputable def faceCircleHomeomorph
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid) (f : P.Face) :
    Circle ≃ₜ Circle :=
  WeightedCircle.circleHomeomorph
    (faceWeights P a f) (faceWeights_positive P a f)
    (faceWeights_ne_nil P a f validP)
noncomputable def faceHomeomorph
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid) (f : P.Face) :
    PolygonCell (P.boundary f).length ≃ₜ
      PolygonCell ((expand P a).boundary (faceEquiv P a f)).length :=
  PolygonCell.radialHomeomorph (faceCircleHomeomorph P a validP f)
noncomputable def preHomeomorph
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid) :
    P.PolygonalPreRealization ≃ₜ (expand P a).PolygonalPreRealization :=
  (IsHomeomorph.sigmaMap (faceEquiv P a).bijective
      (fun f => (faceHomeomorph P a validP f).isHomeomorph)).homeomorph
    (Sigma.map (faceEquiv P a) fun f => faceHomeomorph P a validP f)
@[simp]
theorem faceHomeomorph_ofCircle
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid) (f : P.Face) (z : Circle) :
    faceHomeomorph P a validP f
        (PolygonCell.ofCircle (P.boundary f).length z) =
      PolygonCell.ofCircle
        ((expand P a).boundary (faceEquiv P a f)).length
        (faceCircleHomeomorph P a validP f z) := by
  exact PolygonCell.radialHomeomorph_ofCircle _ _
theorem faceHomeomorph_side
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid) (f : P.Face)
    (i : Fin (P.boundary f).length) (t : unitInterval) :
    faceHomeomorph P a validP f (PolygonCell.side i t) =
      PolygonCell.ofCircle
        ((expand P a).boundary (faceEquiv P a f)).length
        (Circle.exp
          (2 * Real.pi /
              ((expand P a).boundary (faceEquiv P a f)).length *
            (((faceWeights P a f).take i).sum +
              (faceWeights P a f).get
                  (Fin.cast (faceWeights_length P a f).symm i) *
                (t : ℝ)))) := by
  rw [show PolygonCell.side i t =
      PolygonCell.ofCircle (P.boundary f).length
        (Circle.exp
          (2 * Real.pi / (P.boundary f).length *
            ((i : ℝ) + (t : ℝ)))) by
    apply PolygonCell.ext
    change (Circle.exp (PolygonCell.sideAngle i t) : ℂ) =
      (Circle.exp
        (2 * Real.pi / (P.boundary f).length *
          ((i : ℝ) + (t : ℝ))) : Circle)
    congr 2
    unfold PolygonCell.sideAngle
    ring]
  rw [faceHomeomorph_ofCircle]
  apply congrArg (PolygonCell.ofCircle
    ((expand P a).boundary (faceEquiv P a f)).length)
  simpa only [faceCircleHomeomorph, faceWeights_length,
      faceWeights_sum, Fin.val_cast] using
    WeightedCircle.circleHomeomorph_exp_index_add'
      (faceWeights P a f) (faceWeights_positive P a f)
      (faceWeights_ne_nil P a f validP)
      (Fin.cast (faceWeights_length P a f).symm i) t
theorem faceHomeomorph_side_of_not_selected
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid) (f : P.Face)
    (i : Fin (P.boundary f).length)
    (hnot : edgeOfDart ((P.boundary f).get i) ≠ a)
    (t : unitInterval) :
    faceHomeomorph P a validP f (PolygonCell.side i t) =
      PolygonCell.side (expandedStartIndex P a f i) t := by
  rw [faceHomeomorph_side]
  apply PolygonCell.ext
  change
    (Circle.exp
      (2 * Real.pi /
          ((expand P a).boundary (faceEquiv P a f)).length *
        (((faceWeights P a f).take i).sum +
          (faceWeights P a f).get
              (Fin.cast (faceWeights_length P a f).symm i) *
            (t : ℝ))) : ℂ) =
      (Circle.exp
        (PolygonCell.sideAngle (expandedStartIndex P a f i) t) : ℂ)
  rw [faceWeights_get,
    (dartWeight_eq_one_iff a _).2 hnot]
  unfold PolygonCell.sideAngle
  rw [expandedStartIndex_val]
  push_cast
  ring
def firstHalfParameter (t : unitInterval) (h : (t : ℝ) ≤ 1 / 2) :
    unitInterval :=
  ⟨2 * (t : ℝ), mul_nonneg (by norm_num) t.property.1, by linarith⟩
def secondHalfParameter (t : unitInterval) (h : 1 / 2 ≤ (t : ℝ)) :
    unitInterval :=
  ⟨2 * (t : ℝ) - 1, by linarith, by linarith [t.property.2]⟩
@[simp]
theorem firstHalfParameter_val (t : unitInterval)
    (h : (t : ℝ) ≤ 1 / 2) :
    (firstHalfParameter t h : ℝ) = 2 * (t : ℝ) :=
  rfl
@[simp]
theorem secondHalfParameter_val (t : unitInterval)
    (h : 1 / 2 ≤ (t : ℝ)) :
    (secondHalfParameter t h : ℝ) = 2 * (t : ℝ) - 1 :=
  rfl
theorem faceHomeomorph_side_firstHalf
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid) (f : P.Face)
    (i : Fin (P.boundary f).length)
    (hselected : edgeOfDart ((P.boundary f).get i) = a)
    (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) :
    faceHomeomorph P a validP f (PolygonCell.side i t) =
      PolygonCell.side (expandedStartIndex P a f i)
        (firstHalfParameter t ht) := by
  rw [faceHomeomorph_side]
  apply PolygonCell.ext
  change
    (Circle.exp
      (2 * Real.pi /
          ((expand P a).boundary (faceEquiv P a f)).length *
        (((faceWeights P a f).take i).sum +
          (faceWeights P a f).get
              (Fin.cast (faceWeights_length P a f).symm i) *
            (t : ℝ))) : ℂ) =
      (Circle.exp
        (PolygonCell.sideAngle (expandedStartIndex P a f i)
          (firstHalfParameter t ht)) : ℂ)
  rw [faceWeights_get,
    (dartWeight_eq_two_iff a _).2 hselected]
  unfold PolygonCell.sideAngle
  rw [expandedStartIndex_val, firstHalfParameter_val]
  push_cast
  ring
theorem faceHomeomorph_side_secondHalf
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid) (f : P.Face)
    (i : Fin (P.boundary f).length)
    (hselected : edgeOfDart ((P.boundary f).get i) = a)
    (t : unitInterval) (ht : 1 / 2 ≤ (t : ℝ)) :
    faceHomeomorph P a validP f (PolygonCell.side i t) =
      PolygonCell.side (secondExpandedIndex P a f i hselected)
        (secondHalfParameter t ht) := by
  rw [faceHomeomorph_side]
  apply PolygonCell.ext
  change
    (Circle.exp
      (2 * Real.pi /
          ((expand P a).boundary (faceEquiv P a f)).length *
        (((faceWeights P a f).take i).sum +
          (faceWeights P a f).get
              (Fin.cast (faceWeights_length P a f).symm i) *
            (t : ℝ))) : ℂ) =
      (Circle.exp
        (PolygonCell.sideAngle
          (secondExpandedIndex P a f i hselected)
          (secondHalfParameter t ht)) : ℂ)
  rw [faceWeights_get,
    (dartWeight_eq_two_iff a _).2 hselected]
  unfold PolygonCell.sideAngle
  rw [secondExpandedIndex_val, secondHalfParameter_val]
  push_cast
  ring
theorem preHomeomorph_occurrenceSide_of_not_selected
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid) (o : P.BoundaryOccurrence)
    (hnot : o.edge ≠ a) (t : unitInterval) :
    preHomeomorph P a validP ((P.occurrenceSide o).point t) =
      ((expand P a).occurrenceSide
        (expandedOccurrenceAt P a ⟨o, zeroOffset a o.dart⟩)).point t := by
  rcases o with ⟨f, i⟩
  change
    (⟨faceEquiv P a f,
        faceHomeomorph P a validP f (PolygonCell.side i t)⟩ :
      (expand P a).PolygonalPreRealization) =
      ⟨faceEquiv P a f,
        PolygonCell.side
          (expandedOffsetIndex P a f i
            (zeroOffset a ((P.boundary f).get i))) t⟩
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    rw [faceHomeomorph_side_of_not_selected P a validP f i hnot]
    congr 2
theorem preHomeomorph_occurrenceSide_firstHalf
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid) (o : P.BoundaryOccurrence)
    (hselected : o.edge = a) (t : unitInterval)
    (ht : (t : ℝ) ≤ 1 / 2) :
    preHomeomorph P a validP ((P.occurrenceSide o).point t) =
      ((expand P a).occurrenceSide
        (expandedOccurrenceAt P a
          ⟨o, zeroOffset a o.dart⟩)).point
        (firstHalfParameter t ht) := by
  rcases o with ⟨f, i⟩
  change
    (⟨faceEquiv P a f,
        faceHomeomorph P a validP f (PolygonCell.side i t)⟩ :
      (expand P a).PolygonalPreRealization) =
      ⟨faceEquiv P a f,
        PolygonCell.side
          (expandedOffsetIndex P a f i
            (zeroOffset a ((P.boundary f).get i)))
          (firstHalfParameter t ht)⟩
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    rw [faceHomeomorph_side_firstHalf P a validP f i hselected t ht]
    congr 2
theorem preHomeomorph_occurrenceSide_secondHalf
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid) (o : P.BoundaryOccurrence)
    (hselected : o.edge = a) (t : unitInterval)
    (ht : 1 / 2 ≤ (t : ℝ)) :
    preHomeomorph P a validP ((P.occurrenceSide o).point t) =
      ((expand P a).occurrenceSide
        (expandedOccurrenceAt P a
          ⟨o, oneOffset a o.dart hselected⟩)).point
        (secondHalfParameter t ht) := by
  rcases o with ⟨f, i⟩
  have hselected' :
      edgeOfDart ((P.boundary f).get i) = a :=
    hselected
  change
    (⟨faceEquiv P a f,
        faceHomeomorph P a validP f (PolygonCell.side i t)⟩ :
      (expand P a).PolygonalPreRealization) =
      ⟨faceEquiv P a f,
        PolygonCell.side
          (expandedOffsetIndex P a f i
            (oneOffset a ((P.boundary f).get i) hselected'))
          (secondHalfParameter t ht)⟩
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    rw [faceHomeomorph_side_secondHalf P a validP f i hselected t ht]
    congr 2
@[simp]
theorem oppositePairedOffset_val
    {P : FiniteCyclicPresentation} (a : P.Edge)
    (pairing : P.BoundaryPairing)
    (hcompatible : pairing.target.dart = pairing.source.dart.flip)
    (k : Fin (dartWeight a pairing.source.dart)) :
    (oppositePairedOffset a pairing hcompatible k).val =
      dartWeight a pairing.source.dart - (k.val + 1) := by
  rfl
theorem symm_firstHalfParameter
    (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) :
    unitInterval.symm (firstHalfParameter t ht) =
      secondHalfParameter (unitInterval.symm t) (by
        change 1 / 2 ≤ 1 - (t : ℝ)
        linarith) := by
  apply Subtype.ext
  simp [firstHalfParameter, secondHalfParameter, unitInterval.symm]
  ring
theorem symm_secondHalfParameter
    (t : unitInterval) (ht : 1 / 2 ≤ (t : ℝ)) :
    unitInterval.symm (secondHalfParameter t ht) =
      firstHalfParameter (unitInterval.symm t) (by
        change 1 - (t : ℝ) ≤ 1 / 2
        linarith) := by
  apply Subtype.ext
  simp [firstHalfParameter, secondHalfParameter, unitInterval.symm]
  ring
theorem expandedPairingSame_related
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validQ : (expand P a).IsSurfaceValid)
    (pairing : P.BoundaryPairing)
    (hcompatible : pairing.target.dart = pairing.source.dart)
    (k : Fin (dartWeight a pairing.source.dart))
    (u : unitInterval) :
    (expand P a).PolygonalGluingRel validQ
      (((expand P a).occurrenceSide
        (expandedOccurrenceAt P a ⟨pairing.source, k⟩)).point u)
      (((expand P a).occurrenceSide
        (expandedOccurrenceAt P a
          ⟨pairing.target,
            samePairedOffset a pairing hcompatible k⟩)).point u) := by
  exact PolygonGluing.related_of_mem
    (expandedPairingSame P a pairing hcompatible k).identification
    (pairing_identification_mem validQ
      (expandedPairingSame P a pairing hcompatible k)) u
theorem expandedPairingOpposite_related
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validQ : (expand P a).IsSurfaceValid)
    (pairing : P.BoundaryPairing)
    (hcompatible : pairing.target.dart = pairing.source.dart.flip)
    (k : Fin (dartWeight a pairing.source.dart))
    (u : unitInterval) :
    (expand P a).PolygonalGluingRel validQ
      (((expand P a).occurrenceSide
        (expandedOccurrenceAt P a ⟨pairing.source, k⟩)).point u)
      (((expand P a).occurrenceSide
        (expandedOccurrenceAt P a
          ⟨pairing.target,
            oppositePairedOffset a pairing hcompatible k⟩)).point
        (unitInterval.symm u)) := by
  exact PolygonGluing.related_of_mem
    (expandedPairingOpposite P a pairing hcompatible k).identification
    (pairing_identification_mem validQ
      (expandedPairingOpposite P a pairing hcompatible k)) u
theorem preHomeomorph_generator_related
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid) (pairing : P.BoundaryPairing)
    (t : unitInterval) :
    (expand P a).PolygonalGluingRel (expand_isSurfaceValid P a validP)
      (preHomeomorph P a validP
        (pairing.identification.source.point t))
      (preHomeomorph P a validP
        (pairing.identification.target.point
          (pairing.identification.parameter t))) := by
  let validQ := expand_isSurfaceValid P a validP
  change
    (expand P a).PolygonalGluingRel validQ
      (preHomeomorph P a validP
        ((P.occurrenceSide pairing.source).point t))
      (preHomeomorph P a validP
        ((P.occurrenceSide pairing.target).point
          (pairing.identification.parameter t)))
  have hedge : pairing.target.edge = pairing.source.edge :=
    BoundaryPairing.target_edge_eq_source_edge pairing
  cases hdirection : pairing.direction with
  | same =>
      have hcompatible : pairing.target.dart = pairing.source.dart := by
        simpa only [hdirection] using pairing.compatible
      have hparameter :
          pairing.identification.parameter t = t := by
        simp [BoundaryPairing.identification, PolygonGluing.Identification.parameter,
          hdirection]
      rw [hparameter]
      by_cases hselected : pairing.source.edge = a
      · have htargetSelected : pairing.target.edge = a :=
          hedge.trans hselected
        by_cases ht : (t : ℝ) ≤ 1 / 2
        · rw [preHomeomorph_occurrenceSide_firstHalf
              P a validP pairing.source hselected t ht,
            preHomeomorph_occurrenceSide_firstHalf
              P a validP pairing.target htargetSelected t ht]
          have hoffset :
              samePairedOffset a pairing hcompatible
                  (zeroOffset a pairing.source.dart) =
                zeroOffset a pairing.target.dart := by
            apply Fin.ext
            rfl
          rw [← hoffset]
          exact expandedPairingSame_related P a validQ pairing hcompatible
            (zeroOffset a pairing.source.dart) (firstHalfParameter t ht)
        · have ht' : 1 / 2 ≤ (t : ℝ) := le_of_not_ge ht
          rw [preHomeomorph_occurrenceSide_secondHalf
              P a validP pairing.source hselected t ht',
            preHomeomorph_occurrenceSide_secondHalf
              P a validP pairing.target htargetSelected t ht']
          have hoffset :
              samePairedOffset a pairing hcompatible
                  (oneOffset a pairing.source.dart hselected) =
                oneOffset a pairing.target.dart htargetSelected := by
            apply Fin.ext
            rfl
          rw [← hoffset]
          exact expandedPairingSame_related P a validQ pairing hcompatible
            (oneOffset a pairing.source.dart hselected)
            (secondHalfParameter t ht')
      · have htargetNot : pairing.target.edge ≠ a := by
          rw [hedge]
          exact hselected
        rw [preHomeomorph_occurrenceSide_of_not_selected
              P a validP pairing.source hselected t,
            preHomeomorph_occurrenceSide_of_not_selected
              P a validP pairing.target htargetNot t]
        have hoffset :
            samePairedOffset a pairing hcompatible
                (zeroOffset a pairing.source.dart) =
              zeroOffset a pairing.target.dart := by
          apply Fin.ext
          rfl
        rw [← hoffset]
        exact expandedPairingSame_related P a validQ pairing hcompatible
          (zeroOffset a pairing.source.dart) t
  | opposite =>
      have hcompatible :
          pairing.target.dart = pairing.source.dart.flip := by
        simpa only [hdirection] using pairing.compatible
      have hparameter :
          pairing.identification.parameter t = unitInterval.symm t := by
        simp [BoundaryPairing.identification, PolygonGluing.Identification.parameter,
          hdirection, PolygonGluing.ParameterDirection.homeomorph_opposite_apply]
      rw [hparameter]
      by_cases hselected : pairing.source.edge = a
      · have htargetSelected : pairing.target.edge = a :=
          hedge.trans hselected
        by_cases ht : (t : ℝ) ≤ 1 / 2
        · have hsymmHalf :
              1 / 2 ≤ (unitInterval.symm t : ℝ) := by
            change 1 / 2 ≤ 1 - (t : ℝ)
            linarith
          rw [preHomeomorph_occurrenceSide_firstHalf
              P a validP pairing.source hselected t ht,
            preHomeomorph_occurrenceSide_secondHalf
              P a validP pairing.target htargetSelected
                (unitInterval.symm t) hsymmHalf]
          have hoffset :
              oppositePairedOffset a pairing hcompatible
                  (zeroOffset a pairing.source.dart) =
                oneOffset a pairing.target.dart htargetSelected := by
            apply Fin.ext
            have hw :
                dartWeight a pairing.source.dart = 2 :=
              (dartWeight_eq_two_iff a _).2 hselected
            simp [oppositePairedOffset_val, hw, zeroOffset, oneOffset]
          rw [← hoffset, ← symm_firstHalfParameter t ht]
          exact expandedPairingOpposite_related P a validQ pairing hcompatible
            (zeroOffset a pairing.source.dart) (firstHalfParameter t ht)
        · have ht' : 1 / 2 ≤ (t : ℝ) := le_of_not_ge ht
          have hsymmHalf :
              (unitInterval.symm t : ℝ) ≤ 1 / 2 := by
            change 1 - (t : ℝ) ≤ 1 / 2
            linarith
          rw [preHomeomorph_occurrenceSide_secondHalf
              P a validP pairing.source hselected t ht',
            preHomeomorph_occurrenceSide_firstHalf
              P a validP pairing.target htargetSelected
                (unitInterval.symm t) hsymmHalf]
          have hoffset :
              oppositePairedOffset a pairing hcompatible
                  (oneOffset a pairing.source.dart hselected) =
                zeroOffset a pairing.target.dart := by
            apply Fin.ext
            have hw :
                dartWeight a pairing.source.dart = 2 :=
              (dartWeight_eq_two_iff a _).2 hselected
            simp [oppositePairedOffset_val, hw, zeroOffset, oneOffset]
          rw [← hoffset, ← symm_secondHalfParameter t ht']
          exact expandedPairingOpposite_related P a validQ pairing hcompatible
            (oneOffset a pairing.source.dart hselected)
            (secondHalfParameter t ht')
      · have htargetNot : pairing.target.edge ≠ a := by
          rw [hedge]
          exact hselected
        rw [preHomeomorph_occurrenceSide_of_not_selected
              P a validP pairing.source hselected t,
            preHomeomorph_occurrenceSide_of_not_selected
              P a validP pairing.target htargetNot (unitInterval.symm t)]
        have hoffset :
            oppositePairedOffset a pairing hcompatible
                (zeroOffset a pairing.source.dart) =
              zeroOffset a pairing.target.dart := by
          apply Fin.ext
          have hw :
              dartWeight a pairing.source.dart = 1 :=
            (dartWeight_eq_one_iff a _).2 hselected
          simp [oppositePairedOffset_val, hw, zeroOffset]
        rw [← hoffset]
        exact expandedPairingOpposite_related P a validQ pairing hcompatible
          (zeroOffset a pairing.source.dart) t
theorem card_expandedSourcePosition
    (P : FiniteCyclicPresentation) (a : P.Edge) :
    Fintype.card (ExpandedSourcePosition P a) =
      Fintype.card (expand P a).BoundaryOccurrence := by
  simp only [ExpandedSourcePosition, BoundaryOccurrence,
    Fintype.card_sigma, Fintype.card_fin]
  rw [Fintype.sum_sigma]
  calc
    (∑ f : P.Face,
        ∑ i : Fin (P.boundary f).length,
          dartWeight a ((P.boundary f).get i)) =
        ∑ f : P.Face, (faceWeights P a f).sum := by
      apply Finset.sum_congr rfl
      intro f _hf
      rw [← List.sum_ofFn]
      congr 1
      ext i
      simp [faceWeights]
    _ = ∑ q : (expand P a).Face,
          ((expand P a).boundary q).length := by
      apply Fintype.sum_equiv (faceEquiv P a)
      intro f
      exact faceWeights_sum P a f
noncomputable def expandedOccurrenceEquiv
    (P : FiniteCyclicPresentation) (a : P.Edge) :
    ExpandedSourcePosition P a ≃ (expand P a).BoundaryOccurrence :=
  Equiv.ofBijective (expandedOccurrenceAt P a)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨expandedOccurrenceAt_injective P a,
        card_expandedSourcePosition P a⟩)
def contractExpandedEdge {n : ℕ} (a : Fin n) : Fin (n + 1) → Fin n :=
  Fin.lastCases a id
@[simp]
theorem contractExpandedEdge_castSucc {n : ℕ} (a e : Fin n) :
    contractExpandedEdge a e.castSucc = e := by
  simp [contractExpandedEdge]
@[simp]
theorem contractExpandedEdge_freshEdge {n : ℕ} (a : Fin n) :
    contractExpandedEdge a (freshEdge n) = a := by
  simp [contractExpandedEdge, freshEdge]
theorem contractExpandedEdge_expandedSubedge {n : ℕ} (a : Fin n)
    (d : SignedDart (Fin n)) (k : Fin (dartWeight a d)) :
    contractExpandedEdge a (expandedSubedge a d k) = edgeOfDart d := by
  cases d with
  | pos e =>
      by_cases he : e = a
      · subst e
        have hk : k.val < 2 := by
          simpa [dartWeight, edgeOfDart] using k.isLt
        interval_cases hkval : k.val <;>
          simp [Fin.cast,Fin.rev,expandedSubedge, expandDart, dartWeight, edgeOfDart,
            hkval, firstSubedge]
      · have hk0 : k.val = 0 := by
          have hk : k.val < 1 := by
            simpa [dartWeight, edgeOfDart, he] using k.isLt
          omega
        simp [expandedSubedge, expandDart, dartWeight, edgeOfDart,
          he, hk0]
  | neg e =>
      by_cases he : e = a
      · subst e
        have hk : k.val < 2 := by
          simpa [dartWeight, edgeOfDart] using k.isLt
        interval_cases hkval : k.val <;>
          simp [Fin.cast,Fin.rev,expandedSubedge, expandDart, dartWeight, edgeOfDart,
            hkval, firstSubedge]
      · have hk0 : k.val = 0 := by
          have hk : k.val < 1 := by
            simpa [dartWeight, edgeOfDart, he] using k.isLt
          omega
        simp [expandedSubedge, expandDart, dartWeight, edgeOfDart,
          he, hk0]
theorem sourceEdge_eq_of_expandedSubedge_eq {n : ℕ} (a : Fin n)
    {d e : SignedDart (Fin n)}
    {k : Fin (dartWeight a d)} {l : Fin (dartWeight a e)}
    (h : expandedSubedge a d k = expandedSubedge a e l) :
    edgeOfDart d = edgeOfDart e := by
  have := congrArg (contractExpandedEdge a) h
  simpa only [contractExpandedEdge_expandedSubedge] using this
theorem expandedSubedge_injective_offset {n : ℕ} (a : Fin n)
    (d : SignedDart (Fin n)) :
    Function.Injective (expandedSubedge a d) := by
  intro k l h
  cases d with
  | pos e =>
      by_cases he : e = a
      · subst e
        have hk : k.val < 2 := by
          simpa [dartWeight, edgeOfDart] using k.isLt
        have hl : l.val < 2 := by
          simpa [dartWeight, edgeOfDart] using l.isLt
        apply Fin.ext
        interval_cases hkval : k.val <;>
          interval_cases hlval : l.val <;>
          simp [Fin.cast,Fin.rev,expandedSubedge, expandDart, dartWeight, edgeOfDart,
            hkval, hlval,
            firstSubedge_ne_freshEdge,
            (firstSubedge_ne_freshEdge a).symm] at h ⊢
      · apply Fin.ext
        have hk : k.val < 1 := by
          simpa [dartWeight, edgeOfDart, he] using k.isLt
        have hl : l.val < 1 := by
          simpa [dartWeight, edgeOfDart, he] using l.isLt
        omega
  | neg e =>
      by_cases he : e = a
      · subst e
        have hk : k.val < 2 := by
          simpa [dartWeight, edgeOfDart] using k.isLt
        have hl : l.val < 2 := by
          simpa [dartWeight, edgeOfDart] using l.isLt
        apply Fin.ext
        interval_cases hkval : k.val <;>
          interval_cases hlval : l.val <;>
          simp [Fin.cast,Fin.rev,expandedSubedge, expandDart, dartWeight, edgeOfDart,
            hkval, hlval,
            firstSubedge_ne_freshEdge,
            (firstSubedge_ne_freshEdge a).symm] at h ⊢
      · apply Fin.ext
        have hk : k.val < 1 := by
          simpa [dartWeight, edgeOfDart, he] using k.isLt
        have hl : l.val < 1 := by
          simpa [dartWeight, edgeOfDart, he] using l.isLt
        omega
theorem expandedOccurrenceAt_edge
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (p : ExpandedSourcePosition P a) :
    (expandedOccurrenceAt P a p).edge =
      expandedSubedge a p.1.dart p.2 := by
  rw [BoundaryOccurrence.edge, expandedOccurrenceAt_dart]
  rfl
theorem expandedSourcePosition_eq_of_fst_eq_of_subedge_eq
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (p q : ExpandedSourcePosition P a)
    (hfst : p.1 = q.1)
    (hedge :
      expandedSubedge a p.1.dart p.2 =
        expandedSubedge a q.1.dart q.2) :
    p = q := by
  rcases p with ⟨o, k⟩
  rcases q with ⟨o', l⟩
  cases hfst
  have hkl : k = l :=
    expandedSubedge_injective_offset a o.dart hedge
  subst l
  rfl
theorem expandedSourcePosition_mk_transport
    (P : FiniteCyclicPresentation) (a : P.Edge)
    {o o' : P.BoundaryOccurrence} (h : o = o')
    (k : Fin (dartWeight a o'.dart)) :
    (⟨o, h.symm ▸ k⟩ : ExpandedSourcePosition P a) = ⟨o', k⟩ := by
  cases h
  rfl
theorem BoundaryPairing.direction_eq_of_source_target_eq
    {P : FiniteCyclicPresentation} (p q : P.BoundaryPairing)
    (hsource : p.source = q.source) (htarget : p.target = q.target) :
    p.direction = q.direction := by
  have hsourceDart := congrArg BoundaryOccurrence.dart hsource
  have htargetDart := congrArg BoundaryOccurrence.dart htarget
  cases hp : p.direction <;> cases hq : q.direction
  · rfl
  · have hpcompat : p.target.dart = p.source.dart := by
      simpa only [hp] using p.compatible
    have hqcompat : q.target.dart = q.source.dart.flip := by
      simpa only [hq] using q.compatible
    have hbad : p.source.dart = p.source.dart.flip := by
      calc
        p.source.dart = p.target.dart := hpcompat.symm
        _ = q.target.dart := htargetDart
        _ = q.source.dart.flip := hqcompat
        _ = p.source.dart.flip := congrArg SignedDart.flip hsourceDart.symm
    cases hdart : p.source.dart <;>
      simp [hdart, SignedDart.flip] at hbad
  · have hpcompat : p.target.dart = p.source.dart.flip := by
      simpa only [hp] using p.compatible
    have hqcompat : q.target.dart = q.source.dart := by
      simpa only [hq] using q.compatible
    have hbad : p.source.dart.flip = p.source.dart := by
      calc
        p.source.dart.flip = p.target.dart := hpcompat.symm
        _ = q.target.dart := htargetDart
        _ = q.source.dart := hqcompat
        _ = p.source.dart := hsourceDart.symm
    cases hdart : p.source.dart <;>
      simp [hdart, SignedDart.flip] at hbad
  · rfl
theorem BoundaryPairing.eq_of_source_target_direction_eq
    {P : FiniteCyclicPresentation} (p q : P.BoundaryPairing)
    (hsource : p.source = q.source) (htarget : p.target = q.target)
    (hdirection : p.direction = q.direction) :
    p = q := by
  cases p
  cases q
  simp_all
theorem exists_eq_expandedPairing
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid)
    (q : (expand P a).BoundaryPairing) :
    (∃ (r : P.BoundaryPairing)
        (_hdirection : r.direction = .same)
        (hcompatible : r.target.dart = r.source.dart)
        (k : Fin (dartWeight a r.source.dart)),
        q = expandedPairingSame P a r hcompatible k) ∨
      (∃ (r : P.BoundaryPairing)
        (_hdirection : r.direction = .opposite)
        (hcompatible : r.target.dart = r.source.dart.flip)
        (k : Fin (dartWeight a r.source.dart)),
        q = expandedPairingOpposite P a r hcompatible k) := by
  let e := expandedOccurrenceEquiv P a
  let ps : ExpandedSourcePosition P a := e.symm q.source
  let pt : ExpandedSourcePosition P a := e.symm q.target
  have hps : expandedOccurrenceAt P a ps = q.source :=
    e.apply_symm_apply q.source
  have hpt : expandedOccurrenceAt P a pt = q.target :=
    e.apply_symm_apply q.target
  have hqedge : q.target.edge = q.source.edge :=
    BoundaryPairing.target_edge_eq_source_edge q
  have hsubedge :
      expandedSubedge a ps.1.dart ps.2 =
        expandedSubedge a pt.1.dart pt.2 := by
    have hqedge' := hqedge
    rw [← hpt, ← hps, expandedOccurrenceAt_edge,
      expandedOccurrenceAt_edge] at hqedge'
    exact hqedge'.symm
  have holdEdge : ps.1.edge = pt.1.edge :=
    sourceEdge_eq_of_expandedSubedge_eq a hsubedge
  have holdNe : ps.1 ≠ pt.1 := by
    intro heq
    have hpEq :=
      expandedSourcePosition_eq_of_fst_eq_of_subedge_eq
        P a ps pt heq hsubedge
    apply q.source_ne_target
    calc
      q.source = expandedOccurrenceAt P a ps := hps.symm
      _ = expandedOccurrenceAt P a pt :=
        congrArg (expandedOccurrenceAt P a) hpEq
      _ = q.target := hpt
  have hsourceInternal : ¬P.IsBoundaryEdge ps.1.edge := by
    intro hb
    apply q.source_not_boundary
    rw [← hps, expandedOccurrenceAt_edge]
    exact
      (isBoundaryEdge_expandedSubedge_iff
        P a ps.1.dart ps.2).2 hb
  obtain ⟨r, hrsource⟩ :=
    validP.exists_pairing_source ps.1 hsourceInternal
  obtain ⟨partner, _hpartner, hunique⟩ :=
    validP.exists_unique_partner ps.1 hsourceInternal
  have hrcondition :
      ps.1 ≠ r.target ∧ r.target.edge = ps.1.edge := by
    constructor
    · intro heq
      apply r.source_ne_target
      rw [hrsource, heq]
    · rw [← hrsource]
      exact BoundaryPairing.target_edge_eq_source_edge r
  have htcondition :
      ps.1 ≠ pt.1 ∧ pt.1.edge = ps.1.edge :=
    ⟨holdNe, holdEdge.symm⟩
  have hrtarget : r.target = pt.1 :=
    (hunique r.target hrcondition).trans
      (hunique pt.1 htcondition).symm
  let k : Fin (dartWeight a r.source.dart) :=
    hrsource.symm ▸ ps.2
  have hposition :
      (⟨r.source, k⟩ : ExpandedSourcePosition P a) = ps := by
    change
      (⟨r.source, hrsource.symm ▸ ps.2⟩ :
        ExpandedSourcePosition P a) = ps
    exact (expandedSourcePosition_mk_transport P a hrsource ps.2).trans
      (Sigma.eta ps)
  let validQ := expand_isSurfaceValid P a validP
  cases hdirection : r.direction with
  | same =>
      have hcompatible : r.target.dart = r.source.dart := by
        simpa only [hdirection] using r.compatible
      let er := expandedPairingSame P a r hcompatible k
      have hersource : er.source = q.source := by
        change
          expandedOccurrenceAt P a ⟨r.source, k⟩ = q.source
        rw [hposition, hps]
      obtain ⟨qpartner, _hqpartner, hqunique⟩ :=
        validQ.exists_unique_partner q.source q.source_not_boundary
      have hercondition :
          q.source ≠ er.target ∧ er.target.edge = q.source.edge := by
        constructor
        · intro heq
          apply er.source_ne_target
          exact hersource.trans heq
        · calc
            er.target.edge = er.source.edge :=
              BoundaryPairing.target_edge_eq_source_edge er
            _ = q.source.edge :=
              congrArg BoundaryOccurrence.edge hersource
      have hqcondition :
          q.source ≠ q.target ∧ q.target.edge = q.source.edge :=
        ⟨q.source_ne_target, hqedge⟩
      have hertarget : er.target = q.target :=
        (hqunique er.target hercondition).trans
          (hqunique q.target hqcondition).symm
      have hdirectionEq : q.direction = er.direction :=
        BoundaryPairing.direction_eq_of_source_target_eq q er
          hersource.symm hertarget.symm
      exact Or.inl
        ⟨r, hdirection, hcompatible, k,
          BoundaryPairing.eq_of_source_target_direction_eq q er
            hersource.symm hertarget.symm hdirectionEq⟩
  | opposite =>
      have hcompatible : r.target.dart = r.source.dart.flip := by
        simpa only [hdirection] using r.compatible
      let er := expandedPairingOpposite P a r hcompatible k
      have hersource : er.source = q.source := by
        change
          expandedOccurrenceAt P a ⟨r.source, k⟩ = q.source
        rw [hposition, hps]
      obtain ⟨qpartner, _hqpartner, hqunique⟩ :=
        validQ.exists_unique_partner q.source q.source_not_boundary
      have hercondition :
          q.source ≠ er.target ∧ er.target.edge = q.source.edge := by
        constructor
        · intro heq
          apply er.source_ne_target
          exact hersource.trans heq
        · calc
            er.target.edge = er.source.edge :=
              BoundaryPairing.target_edge_eq_source_edge er
            _ = q.source.edge :=
              congrArg BoundaryOccurrence.edge hersource
      have hqcondition :
          q.source ≠ q.target ∧ q.target.edge = q.source.edge :=
        ⟨q.source_ne_target, hqedge⟩
      have hertarget : er.target = q.target :=
        (hqunique er.target hercondition).trans
          (hqunique q.target hqcondition).symm
      have hdirectionEq : q.direction = er.direction :=
        BoundaryPairing.direction_eq_of_source_target_eq q er
          hersource.symm hertarget.symm
      exact Or.inr
        ⟨r, hdirection, hcompatible, k,
          BoundaryPairing.eq_of_source_target_direction_eq q er
            hersource.symm hertarget.symm hdirectionEq⟩
theorem dartWeight_pos {n : ℕ} (a : Fin n)
    (d : SignedDart (Fin n)) :
    0 < dartWeight a d := by
  unfold dartWeight
  split <;> omega
noncomputable def unexpandParameter {n : ℕ} (a : Fin n) (d : SignedDart (Fin n))
    (k : Fin (dartWeight a d)) (u : unitInterval) : unitInterval :=
  ⟨((k : ℝ) + (u : ℝ)) / dartWeight a d,
    div_nonneg (add_nonneg (Nat.cast_nonneg _) u.property.1)
      (Nat.cast_nonneg _), by
    rw [div_le_one (by exact_mod_cast dartWeight_pos a d)]
    have hk : (k.val : ℝ) + 1 ≤ dartWeight a d := by
      exact_mod_cast k.isLt
    linarith [u.property.2]⟩
@[simp]
theorem unexpandParameter_val {n : ℕ} (a : Fin n)
    (d : SignedDart (Fin n)) (k : Fin (dartWeight a d))
    (u : unitInterval) :
    (unexpandParameter a d k u : ℝ) =
      ((k : ℝ) + (u : ℝ)) / dartWeight a d :=
  rfl
theorem faceHomeomorph_side_unexpand
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid) (f : P.Face)
    (i : Fin (P.boundary f).length)
    (k : Fin (dartWeight a ((P.boundary f).get i)))
    (u : unitInterval) :
    faceHomeomorph P a validP f
        (PolygonCell.side i
          (unexpandParameter a ((P.boundary f).get i) k u)) =
      PolygonCell.side (expandedOffsetIndex P a f i k) u := by
  rw [faceHomeomorph_side]
  change
    PolygonCell.ofCircle
        ((expand P a).boundary (faceEquiv P a f)).length
        (Circle.exp
          (2 * Real.pi /
              ((expand P a).boundary (faceEquiv P a f)).length *
            (((faceWeights P a f).take i).sum +
              (faceWeights P a f).get
                  (Fin.cast (faceWeights_length P a f).symm i) *
                (unexpandParameter a ((P.boundary f).get i) k u : ℝ)))) =
      PolygonCell.ofCircle
        ((expand P a).boundary (faceEquiv P a f)).length
        (Circle.exp
          (PolygonCell.sideAngle (expandedOffsetIndex P a f i k) u))
  apply congrArg
    (PolygonCell.ofCircle
      ((expand P a).boundary (faceEquiv P a f)).length)
  apply congrArg Circle.exp
  rw [faceWeights_get]
  unfold PolygonCell.sideAngle
  rw [expandedOffsetIndex_val, unexpandParameter_val]
  have hw : (dartWeight a ((P.boundary f).get i) : ℝ) ≠ 0 := by
    exact_mod_cast (dartWeight_pos a ((P.boundary f).get i)).ne'
  push_cast
  field_simp [hw]
  ring
theorem preHomeomorph_occurrenceSide_unexpand
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid) (p : ExpandedSourcePosition P a)
    (u : unitInterval) :
    preHomeomorph P a validP
        ((P.occurrenceSide p.1).point
          (unexpandParameter a p.1.dart p.2 u)) =
      ((expand P a).occurrenceSide
        (expandedOccurrenceAt P a p)).point u := by
  rcases p with ⟨⟨f, i⟩, k⟩
  change
    (⟨faceEquiv P a f,
        faceHomeomorph P a validP f
          (PolygonCell.side i
            (unexpandParameter a ((P.boundary f).get i) k u))⟩ :
      (expand P a).PolygonalPreRealization) =
      ⟨faceEquiv P a f,
        PolygonCell.side (expandedOffsetIndex P a f i k) u⟩
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    exact faceHomeomorph_side_unexpand P a validP f i k u
theorem preHomeomorph_symm_expandedOccurrenceAt
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid) (p : ExpandedSourcePosition P a)
    (u : unitInterval) :
    (preHomeomorph P a validP).symm
        (((expand P a).occurrenceSide
          (expandedOccurrenceAt P a p)).point u) =
      (P.occurrenceSide p.1).point
        (unexpandParameter a p.1.dart p.2 u) := by
  apply (preHomeomorph P a validP).injective
  rw [(preHomeomorph P a validP).apply_symm_apply]
  exact (preHomeomorph_occurrenceSide_unexpand P a validP p u).symm
theorem unexpandParameter_cast_eq {n : ℕ} (a : Fin n)
    {d₁ d₂ : SignedDart (Fin n)} (h : d₂ = d₁)
    (k : Fin (dartWeight a d₁)) (u : unitInterval) :
    unexpandParameter a d₂
        (Fin.cast (congrArg (dartWeight a) h.symm) k) u =
      unexpandParameter a d₁ k u := by
  subst d₂
  rfl
theorem unexpandParameter_flip_reverse {n : ℕ} (a : Fin n)
    (d : SignedDart (Fin n)) (k : Fin (dartWeight a d))
    (u : unitInterval) :
    unexpandParameter a d.flip (reverseOffset a d k)
        (unitInterval.symm u) =
      unitInterval.symm (unexpandParameter a d k u) := by
  apply Subtype.ext
  simp only [unexpandParameter_val,
    reverseOffset, Fin.val_cast, Fin.val_rev, dartWeight_flip,
    unitInterval.coe_symm_eq]
  have hk : k.val + 1 ≤ dartWeight a d :=
    k.isLt
  have hw : (dartWeight a d : ℝ) ≠ 0 := by
    exact_mod_cast (dartWeight_pos a d).ne'
  rw [Nat.cast_sub hk]
  push_cast
  field_simp [hw]
  ring
theorem unexpandParameter_samePairedOffset
    {P : FiniteCyclicPresentation} (a : P.Edge)
    (pairing : P.BoundaryPairing)
    (hcompatible : pairing.target.dart = pairing.source.dart)
    (k : Fin (dartWeight a pairing.source.dart)) (u : unitInterval) :
    unexpandParameter a pairing.target.dart
        (samePairedOffset a pairing hcompatible k) u =
      unexpandParameter a pairing.source.dart k u :=
  unexpandParameter_cast_eq a hcompatible k u
theorem unexpandParameter_oppositePairedOffset
    {P : FiniteCyclicPresentation} (a : P.Edge)
    (pairing : P.BoundaryPairing)
    (hcompatible : pairing.target.dart = pairing.source.dart.flip)
    (k : Fin (dartWeight a pairing.source.dart)) (u : unitInterval) :
    unexpandParameter a pairing.target.dart
        (oppositePairedOffset a pairing hcompatible k)
        (unitInterval.symm u) =
      unitInterval.symm
        (unexpandParameter a pairing.source.dart k u) := by
  exact (unexpandParameter_cast_eq a hcompatible
      (reverseOffset a pairing.source.dart k)
      (unitInterval.symm u)).trans
    (unexpandParameter_flip_reverse a pairing.source.dart k u)
theorem preHomeomorph_symm_expandedPairingSame_generator_related
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid) (pairing : P.BoundaryPairing)
    (hdirection : pairing.direction = .same)
    (hcompatible : pairing.target.dart = pairing.source.dart)
    (k : Fin (dartWeight a pairing.source.dart))
    (u : unitInterval) :
    P.PolygonalGluingRel validP
      ((preHomeomorph P a validP).symm
        ((expandedPairingSame P a pairing hcompatible k).identification.source.point u))
      ((preHomeomorph P a validP).symm
        ((expandedPairingSame P a pairing hcompatible k).identification.target.point
          ((expandedPairingSame P a pairing hcompatible k).identification.parameter u))) := by
  change
    P.PolygonalGluingRel validP
      ((preHomeomorph P a validP).symm
        (((expand P a).occurrenceSide
          (expandedOccurrenceAt P a ⟨pairing.source, k⟩)).point u))
      ((preHomeomorph P a validP).symm
        (((expand P a).occurrenceSide
          (expandedOccurrenceAt P a
            ⟨pairing.target,
              samePairedOffset a pairing hcompatible k⟩)).point u))
  rw [preHomeomorph_symm_expandedOccurrenceAt,
    preHomeomorph_symm_expandedOccurrenceAt,
    unexpandParameter_samePairedOffset]
  change
    P.PolygonalGluingRel validP
      ((P.occurrenceSide pairing.source).point
        (unexpandParameter a pairing.source.dart k u))
      ((P.occurrenceSide pairing.target).point
        (unexpandParameter a pairing.source.dart k u))
  simpa [BoundaryPairing.identification,
      PolygonGluing.Identification.parameter, hdirection,
      PolygonGluing.ParameterDirection.homeomorph_opposite_apply] using
    PolygonGluing.related_of_mem pairing.identification
      (pairing_identification_mem validP pairing)
      (unexpandParameter a pairing.source.dart k u)
theorem preHomeomorph_symm_expandedPairingOpposite_generator_related
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid) (pairing : P.BoundaryPairing)
    (hdirection : pairing.direction = .opposite)
    (hcompatible : pairing.target.dart = pairing.source.dart.flip)
    (k : Fin (dartWeight a pairing.source.dart))
    (u : unitInterval) :
    P.PolygonalGluingRel validP
      ((preHomeomorph P a validP).symm
        ((expandedPairingOpposite P a pairing hcompatible k).identification.source.point u))
      ((preHomeomorph P a validP).symm
        ((expandedPairingOpposite P a pairing hcompatible k).identification.target.point
          ((expandedPairingOpposite P a pairing hcompatible k).identification.parameter u))) := by
  change
    P.PolygonalGluingRel validP
      ((preHomeomorph P a validP).symm
        (((expand P a).occurrenceSide
          (expandedOccurrenceAt P a ⟨pairing.source, k⟩)).point u))
      ((preHomeomorph P a validP).symm
        (((expand P a).occurrenceSide
          (expandedOccurrenceAt P a
            ⟨pairing.target,
              oppositePairedOffset a pairing hcompatible k⟩)).point
          (unitInterval.symm u)))
  rw [preHomeomorph_symm_expandedOccurrenceAt,
    preHomeomorph_symm_expandedOccurrenceAt,
    unexpandParameter_oppositePairedOffset]
  change
    P.PolygonalGluingRel validP
      ((P.occurrenceSide pairing.source).point
        (unexpandParameter a pairing.source.dart k u))
      ((P.occurrenceSide pairing.target).point
        (unitInterval.symm
          (unexpandParameter a pairing.source.dart k u)))
  simpa [BoundaryPairing.identification,
      PolygonGluing.Identification.parameter, hdirection,
      PolygonGluing.ParameterDirection.homeomorph_opposite_apply] using
    PolygonGluing.related_of_mem pairing.identification
      (pairing_identification_mem validP pairing)
      (unexpandParameter a pairing.source.dart k u)
theorem preHomeomorph_symm_generator_related
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid) (pairing : (expand P a).BoundaryPairing)
    (t : unitInterval) :
    P.PolygonalGluingRel validP
      ((preHomeomorph P a validP).symm
        (pairing.identification.source.point t))
      ((preHomeomorph P a validP).symm
        (pairing.identification.target.point
          (pairing.identification.parameter t))) := by
  rcases exists_eq_expandedPairing P a validP pairing with
      ⟨r, hdirection, hcompatible, k, rfl⟩ |
      ⟨r, hdirection, hcompatible, k, rfl⟩
  · exact preHomeomorph_symm_expandedPairingSame_generator_related
      P a validP r hdirection hcompatible k t
  · exact preHomeomorph_symm_expandedPairingOpposite_generator_related
      P a validP r hdirection hcompatible k t
theorem preHomeomorph_related
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid) {x y : P.PolygonalPreRealization}
    (hxy : P.PolygonalGluingRel validP x y) :
    (expand P a).PolygonalGluingRel (expand_isSurfaceValid P a validP)
      (preHomeomorph P a validP x) (preHomeomorph P a validP y) := by
  change Relation.EqvGen
    (PolygonGluing.Generator (P.polygonalIdentifications validP)) x y at hxy
  induction hxy with
  | rel _ _ hgenerator =>
      cases hgenerator with
      | glue identification hmem t =>
          rcases hmem with ⟨pairing, rfl⟩
          exact preHomeomorph_generator_related P a validP pairing t
  | refl =>
      exact Relation.EqvGen.refl _
  | symm _ _ _ ih =>
      exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ =>
      exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
theorem preHomeomorph_symm_related
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid)
    {x y : (expand P a).PolygonalPreRealization}
    (hxy :
      (expand P a).PolygonalGluingRel (expand_isSurfaceValid P a validP) x y) :
    P.PolygonalGluingRel validP
      ((preHomeomorph P a validP).symm x)
      ((preHomeomorph P a validP).symm y) := by
  change Relation.EqvGen
    (PolygonGluing.Generator
      ((expand P a).polygonalIdentifications
        (expand_isSurfaceValid P a validP))) x y at hxy
  induction hxy with
  | rel _ _ hgenerator =>
      cases hgenerator with
      | glue identification hmem t =>
          rcases hmem with ⟨pairing, rfl⟩
          exact preHomeomorph_symm_generator_related P a validP pairing t
  | refl =>
      exact Relation.EqvGen.refl _
  | symm _ _ _ ih =>
      exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ =>
      exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
theorem preHomeomorph_related_iff
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid) (x y : P.PolygonalPreRealization) :
    P.PolygonalGluingRel validP x y ↔
      (expand P a).PolygonalGluingRel (expand_isSurfaceValid P a validP)
        (preHomeomorph P a validP x) (preHomeomorph P a validP y) := by
  constructor
  · exact preHomeomorph_related P a validP
  · intro hxy
    simpa only [Homeomorph.symm_apply_apply] using
      preHomeomorph_symm_related P a validP hxy
noncomputable def realizationHomeomorph
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid) :
    P.PolygonalRealization validP ≃ₜ
      (expand P a).PolygonalRealization (expand_isSurfaceValid P a validP) :=
  PolygonGluing.realizationCongr (preHomeomorph P a validP)
    (preHomeomorph_related_iff P a validP)
theorem polygonallyEquivalent
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid) :
    P.PolygonallyEquivalent (expand P a) validP
      (expand_isSurfaceValid P a validP) :=
  ⟨realizationHomeomorph P a validP⟩
end P1
theorem P1Subdivision.preservesPolygonalRealization :
    P1Subdivision.PreservesPolygonalRealization := by
  intro P Q hPQ validP validQ
  rcases hPQ with ⟨a, ⟨e⟩⟩
  let validExpand := P1.expand_isSurfaceValid P a validP
  exact (P1.polygonallyEquivalent P a validP).trans
    (e.polygonallyEquivalent validExpand validQ)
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

end
end PoincareRawPolygon
end
section
open LeanEval.Topology.ClassificationOfSurfaces FiniteCyclicPresentation
open SurfaceCellComplex (SignedDart)
namespace PoincareRawPolygon
noncomputable section
def twice {n : ℕ} (e : Fin n) (s : L n) : List (L (n+1)) :=
  if s.1=e then if s.2 then [(Fin.last n,true),(e.castSucc,true)] else [(e.castSucc,false),(Fin.last n,false)]
  else [(s.1.castSucc,s.2)]
def expand (X : Family) (e : Fin X.1) : Family := ⟨X.1+1,X.2.map (List.flatMap (twice e))⟩

theorem twice_code {n : ℕ} (e : Fin n) (d : SignedDart (Fin n)) :
  twice e (code d) = (P1.expandDart e d).map code := by
  cases d with
  | pos a => by_cases h : a=e <;> simp [h,twice,code,P1.expandDart,P1.firstSubedge,P1.freshEdge]
  | neg a => by_cases h : a=e <;> simp [h,twice,code,P1.expandDart,P1.firstSubedge,P1.freshEdge]
theorem expand_code {n : ℕ} (e : Fin n) (w : List (SignedDart (Fin n))) :
   (w.map code).flatMap (twice e) = (P1.expandWord e w).map code := by
  induction w with
  | nil => rfl
  | cons d w ih => simp only [List.map_cons,List.flatMap_cons,P1.expandWord_cons,List.map_append,twice_code,ih]

theorem raw_expand (P : FiniteCyclicPresentation) (e : P.Edge) :
    raw (P1.expand P e) = expand (raw P) e := by
  change (⟨P.edgeCount+1,(P.faces.map (P1.expandWord e)).map (List.map code)⟩ : Family) =
    ⟨_,(P.faces.map (List.map code)).map (List.flatMap (twice e))⟩
  simp only [List.map_map,Function.comp_def,expand_code]

theorem expand_home (X Y : Family) (vx : good X) (vy : good Y) (he : ∃ e : Fin X.1, Y=expand X e) :
  Nonempty (space X ≃ₜ space Y) := by
  obtain ⟨P,rfl⟩ := raw_surjective X
  obtain ⟨e,rfl⟩ := he
  rw [←raw_expand P e] at vy ⊢
  let vp := valid_of_good P vx
  let vq := valid_of_good _ vy
  obtain ⟨g⟩ := P1Subdivision.preservesPolygonalRealization (P1Subdivision.canonical P e) vp vq
  exact ⟨((home P vp).symm.trans g).trans (home _ vq)⟩

end
end PoincareRawPolygon
end
theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R2_H2_R1.H2 :=
  PoincareRawPolygon.expand_home
