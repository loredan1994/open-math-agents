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
theorem side_one_eq_rotate_zero {n : ℕ} (i : Fin n) :
    side i 1 = side (finRotate n i) 0 := by
  apply PolygonCell.ext
  change (Circle.exp (sideAngle i 1) : ℂ) =
    (Circle.exp (sideAngle (finRotate n i) 0) : ℂ)
  apply congr_arg (fun z : Circle => (z : ℂ))
  apply Circle.exp_eq_exp.mpr
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt i.pos)
  by_cases hi : i = Fin.last n
  · subst i
    refine ⟨1, ?_⟩
    rw [finRotate_last]
    simp [sideAngle]
    field_simp
  · refine ⟨0, ?_⟩
    simp only [sideAngle, Nat.succ_eq_add_one, finRotate_apply, Int.cast_zero, zero_mul,
      add_zero]
    rw [Fin.val_add_one_of_lt (Fin.val_lt_last hi)]
    push_cast
    rw [add_zero]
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
theorem side_zero_eq_side_one_monogon (i : Fin 1) : side i 0 = side i 1 := by
  simpa using (side_one_eq_rotate_zero i).symm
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

/- ClassificationOfSurfaces.LeanEval.ChallengeDeps -/
section
namespace Complex
abbrev ClosedUnitDisc : Type := Metric.closedBall (0 : ℂ) 1
end Complex
namespace LeanEval.Topology.ClassificationOfSurfaces
open Complex Set
end LeanEval.Topology.ClassificationOfSurfaces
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
@[simp]
theorem inverseWord_map_mapDart {α β : Type*}
    (e : EdgeRelabeling α β) (word : List (SignedDart α)) :
    inverseWord (word.map e.mapDart) =
      (inverseWord word).map e.mapDart := by
  simp [inverseWord, List.map_map, Function.comp_def]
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
theorem identification_source {P : FiniteCyclicPresentation} (pairing : P.BoundaryPairing) :
    pairing.identification.source = P.occurrenceSide pairing.source :=
  rfl
@[simp]
theorem identification_target {P : FiniteCyclicPresentation} (pairing : P.BoundaryPairing) :
    pairing.identification.target = P.occurrenceSide pairing.target :=
  rfl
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
def polygonalMk
    (P : FiniteCyclicPresentation) (valid : P.IsSurfaceValid) :
    P.PolygonalPreRealization → P.PolygonalRealization valid :=
  PolygonGluing.mk (P.polygonalIdentifications valid)
theorem continuous_polygonalMk
    (P : FiniteCyclicPresentation) (valid : P.IsSurfaceValid) :
    Continuous (P.polygonalMk valid) :=
  PolygonGluing.continuous_mk (P.polygonalIdentifications valid)
theorem polygonalMk_pairing_eq
    {P : FiniteCyclicPresentation} (valid : P.IsSurfaceValid)
    (pairing : P.BoundaryPairing) (t : unitInterval) :
    P.polygonalMk valid (pairing.identification.source.point t) =
      P.polygonalMk valid
        (pairing.identification.target.point (pairing.identification.parameter t)) :=
  PolygonGluing.mk_source_eq_mk_target pairing.identification
    (pairing_identification_mem valid pairing) t
structure RealizationEquivData
    (P Q : FiniteCyclicPresentation) (validP : P.IsSurfaceValid)
    (validQ : Q.IsSurfaceValid) where
  toPre : P.PolygonalPreRealization → Q.PolygonalRealization validQ
  invPre : Q.PolygonalPreRealization → P.PolygonalRealization validP
  continuous_toPre : Continuous toPre
  continuous_invPre : Continuous invPre
  to_respects :
    ∀ x y, P.PolygonalGluingRel validP x y → toPre x = toPre y
  inv_respects :
    ∀ x y, Q.PolygonalGluingRel validQ x y → invPre x = invPre y
  left_inverse_mk :
    ∀ x, Quotient.lift invPre inv_respects (toPre x) = P.polygonalMk validP x
  right_inverse_mk :
    ∀ y, Quotient.lift toPre to_respects (invPre y) = Q.polygonalMk validQ y
namespace RealizationEquivData
def toQuotient
    {P Q : FiniteCyclicPresentation} {validP : P.IsSurfaceValid}
    {validQ : Q.IsSurfaceValid} (data : RealizationEquivData P Q validP validQ) :
    P.PolygonalRealization validP → Q.PolygonalRealization validQ :=
  Quotient.lift data.toPre data.to_respects
def invQuotient
    {P Q : FiniteCyclicPresentation} {validP : P.IsSurfaceValid}
    {validQ : Q.IsSurfaceValid} (data : RealizationEquivData P Q validP validQ) :
    Q.PolygonalRealization validQ → P.PolygonalRealization validP :=
  Quotient.lift data.invPre data.inv_respects
theorem continuous_toQuotient
    {P Q : FiniteCyclicPresentation} {validP : P.IsSurfaceValid}
    {validQ : Q.IsSurfaceValid} (data : RealizationEquivData P Q validP validQ) :
    Continuous data.toQuotient :=
  data.continuous_toPre.quotient_lift data.to_respects
theorem continuous_invQuotient
    {P Q : FiniteCyclicPresentation} {validP : P.IsSurfaceValid}
    {validQ : Q.IsSurfaceValid} (data : RealizationEquivData P Q validP validQ) :
    Continuous data.invQuotient :=
  data.continuous_invPre.quotient_lift data.inv_respects
noncomputable def homeomorph
    {P Q : FiniteCyclicPresentation} {validP : P.IsSurfaceValid}
    {validQ : Q.IsSurfaceValid} (data : RealizationEquivData P Q validP validQ) :
    P.PolygonalRealization validP ≃ₜ Q.PolygonalRealization validQ where
  toFun := data.toQuotient
  invFun := data.invQuotient
  left_inv := by
    intro q
    induction q using Quotient.inductionOn'
    exact data.left_inverse_mk _
  right_inv := by
    intro q
    induction q using Quotient.inductionOn'
    exact data.right_inverse_mk _
  continuous_toFun := data.continuous_toQuotient
  continuous_invFun := data.continuous_invQuotient
end RealizationEquivData
def PolygonallyEquivalent
    (P Q : FiniteCyclicPresentation) (validP : P.IsSurfaceValid)
    (validQ : Q.IsSurfaceValid) : Prop :=
  Nonempty (P.PolygonalRealization validP ≃ₜ Q.PolygonalRealization validQ)
theorem RealizationEquivData.polygonallyEquivalent
    {P Q : FiniteCyclicPresentation} {validP : P.IsSurfaceValid}
    {validQ : Q.IsSurfaceValid} (data : RealizationEquivData P Q validP validQ) :
    PolygonallyEquivalent P Q validP validQ :=
  ⟨data.homeomorph⟩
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

/- ClassificationOfSurfaces.SphereCarrierGeometry -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
open Complex
open scoped ComplexConjugate
namespace PolygonCell
noncomputable instance (n : ℕ) : CompactSpace (PolygonCell n) :=
  (closedUnitDiscHomeomorph n).symm.compactSpace
end PolygonCell
end ClassificationOfSurfaces
end Topology
end LeanEval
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
@[simp]
theorem edgeOfDart_castSuccDart {n : ℕ} (d : SignedDart (Fin n)) :
    edgeOfDart (castSuccDart d) = (edgeOfDart d).castSucc := by
  cases d <;> rfl
def freshEdge (n : ℕ) : Fin (n + 1) :=
  Fin.last n
def firstSubedge {n : ℕ} (a : Fin n) : Fin (n + 1) :=
  a.castSucc
theorem firstSubedge_ne_freshEdge {n : ℕ} (a : Fin n) :
    firstSubedge a ≠ freshEdge n :=
  Fin.castSucc_ne_last a
def contractDart {n : ℕ} :
    SignedDart (Fin (n + 1)) → Option (SignedDart (Fin n))
  | .pos e => Fin.lastCases none (fun b ↦ some (.pos b)) e
  | .neg e => Fin.lastCases none (fun b ↦ some (.neg b)) e
def contractWord {n : ℕ} (word : List (SignedDart (Fin (n + 1)))) :
    List (SignedDart (Fin n)) :=
  word.filterMap contractDart
@[simp]
theorem contractWord_append {n : ℕ}
    (left right : List (SignedDart (Fin (n + 1)))) :
    contractWord (left ++ right) = contractWord left ++ contractWord right := by
  simp [contractWord]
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
end P1
namespace P1Subdivision
end P1Subdivision
end FiniteCyclicPresentation
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.FiniteCyclicP2 -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace FiniteCyclicPresentation
open SurfaceCellComplex
structure P2Cut (P : FiniteCyclicPresentation) where
  face : P.OrientedFace
  left : List P.Dart
  right : List P.Dart
  boundary_rotated : (P.orientedBoundary face).IsRotated (left ++ right)
namespace P2Cut
def swap {P : FiniteCyclicPresentation} (cut : P2Cut P) : P2Cut P where
  face := cut.face
  left := cut.right
  right := cut.left
  boundary_rotated :=
    cut.boundary_rotated.trans List.isRotated_append
def flip {P : FiniteCyclicPresentation} (cut : P2Cut P) : P2Cut P where
  face := cut.face.flip
  left := inverseWord cut.right
  right := inverseWord cut.left
  boundary_rotated := by
    rw [P.orientedBoundary_flip]
    simpa only [inverseWord_append] using
      inverseWord_isRotated cut.boundary_rotated
@[simp]
theorem swap_face {P : FiniteCyclicPresentation} (cut : P2Cut P) :
    cut.swap.face = cut.face :=
  rfl
@[simp]
theorem flip_face {P : FiniteCyclicPresentation} (cut : P2Cut P) :
    cut.flip.face = cut.face.flip :=
  rfl
@[simp]
theorem flip_flip {P : FiniteCyclicPresentation} (cut : P2Cut P) :
    cut.flip.flip = cut := by
  cases cut
  simp [flip]
end P2Cut
namespace P2
def freshEdge (P : FiniteCyclicPresentation) : Fin (P.edgeCount + 1) :=
  P1.freshEdge P.edgeCount
def retainWord {n : ℕ} (word : List (SignedDart (Fin n))) :
    List (SignedDart (Fin (n + 1))) :=
  word.map P1.castSuccDart
def storedWord {α : Type*} (orientation : Bool)
    (word : List (SignedDart α)) : List (SignedDart α) :=
  if orientation then inverseWord word else word
@[simp]
theorem castSuccDart_flip {n : ℕ} (d : SignedDart (Fin n)) :
    P1.castSuccDart d.flip = (P1.castSuccDart d).flip := by
  cases d <;> rfl
@[simp]
theorem retainWord_inverseWord {n : ℕ}
    (word : List (SignedDart (Fin n))) :
    retainWord (inverseWord word) = inverseWord (retainWord word) := by
  simp [retainWord, inverseWord, List.map_map, Function.comp_def]
@[simp]
theorem storedWord_false {α : Type*} (word : List (SignedDart α)) :
    storedWord false word = word :=
  rfl
@[simp]
theorem storedWord_true {α : Type*} (word : List (SignedDart α)) :
    storedWord true word = inverseWord word :=
  rfl
@[simp]
theorem contractDart_castSuccDart {n : ℕ} (d : SignedDart (Fin n)) :
    P1.contractDart (P1.castSuccDart d) = some d := by
  cases d <;> simp [P1.contractDart, P1.castSuccDart]
@[simp]
theorem contractWord_retainWord {n : ℕ}
    (word : List (SignedDart (Fin n))) :
    P1.contractWord (retainWord word) = word := by
  induction word with
  | nil => rfl
  | cons d word ih =>
      rw [retainWord, List.map_cons]
      rw [P1.contractWord]
      simp only [List.filterMap_cons, contractDart_castSuccDart]
      exact congrArg (List.cons d) ih
def selectedOrientedBoundary (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    List (SignedDart (Fin (P.edgeCount + 1))) :=
  retainWord cut.left ++ [.pos (freshEdge P)]
def rightOrientedBoundary (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    List (SignedDart (Fin (P.edgeCount + 1))) :=
  .neg (freshEdge P) :: retainWord cut.right
def selectedBoundary (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    List (SignedDart (Fin (P.edgeCount + 1))) :=
  storedWord cut.face.orientation (selectedOrientedBoundary P cut)
def rightBoundary (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    List (SignedDart (Fin (P.edgeCount + 1))) :=
  storedWord cut.face.orientation (rightOrientedBoundary P cut)
def faceWord (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    Fin (P.faces.length + 1) → List (SignedDart (Fin (P.edgeCount + 1))) :=
  Fin.lastCases (rightBoundary P cut) fun f ↦
    if f = cut.face.face then
      selectedBoundary P cut
    else
      retainWord (P.boundary f)
def split (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    FiniteCyclicPresentation where
  edgeCount := P.edgeCount + 1
  faces := List.ofFn (faceWord P cut)
@[simp]
theorem split_faces_length (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    (split P cut).faces.length = P.faces.length + 1 := by
  simp [split]
def faceEquiv (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    Fin (P.faces.length + 1) ≃ (split P cut).Face :=
  finCongr (split_faces_length P cut).symm
def oldFace (P : FiniteCyclicPresentation) (cut : P2Cut P) (f : P.Face) :
    (split P cut).Face :=
  faceEquiv P cut f.castSucc
def rightFace (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    (split P cut).Face :=
  faceEquiv P cut (Fin.last P.faces.length)
theorem face_cases (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (q : (split P cut).Face) :
    (∃ f : P.Face, q = oldFace P cut f) ∨ q = rightFace P cut := by
  let i := (faceEquiv P cut).symm q
  have hi : faceEquiv P cut i = q :=
    (faceEquiv P cut).apply_symm_apply q
  refine Fin.lastCases
    (motive := fun j ↦ faceEquiv P cut j = q →
      (∃ f : P.Face, q = oldFace P cut f) ∨ q = rightFace P cut)
    ?_ (fun f h ↦ Or.inl ⟨f, h.symm⟩) i hi
  intro h
  exact Or.inr h.symm
@[simp]
theorem split_boundary_index (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (q : Fin (P.faces.length + 1)) :
    (split P cut).boundary (faceEquiv P cut q) = faceWord P cut q := by
  unfold boundary split
  rw [List.get_ofFn]
  apply congrArg (faceWord P cut)
  apply Fin.ext
  rfl
@[simp]
theorem split_boundary_old (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (f : P.Face) :
    (split P cut).boundary (oldFace P cut f) =
      if f = cut.face.face then
        selectedBoundary P cut
      else
        retainWord (P.boundary f) := by
  simp [oldFace, faceWord] <;> rfl
theorem split_boundary_selected (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    (split P cut).boundary (oldFace P cut cut.face.face) =
      selectedBoundary P cut := by
  simp <;> rfl
theorem split_boundary_old_of_ne (P : FiniteCyclicPresentation) (cut : P2Cut P)
    {f : P.Face} (h : f ≠ cut.face.face) :
    (split P cut).boundary (oldFace P cut f) =
      retainWord (P.boundary f) := by
  simp [h] <;> rfl
@[simp]
theorem split_boundary_right (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    (split P cut).boundary (rightFace P cut) = rightBoundary P cut := by
  simp [rightFace, faceWord] <;> rfl
@[simp]
theorem retainWord_eq_nil_iff {n : ℕ}
    (word : List (SignedDart (Fin n))) :
    retainWord word = [] ↔ word = [] := by
  exact List.map_eq_nil_iff
theorem count_retainWord_castSucc {n : ℕ} (e : Fin n)
    (word : List (SignedDart (Fin n))) :
    ((retainWord word).map edgeOfDart).count e.castSucc =
      (word.map edgeOfDart).count e := by
  have hcount :=
    List.count_map_of_injective (word.map edgeOfDart)
      Fin.castSucc (Fin.castSucc_injective n) e
  simpa [retainWord, List.map_map, Function.comp_def] using hcount
theorem count_storedWord (orientation : Bool) {α : Type*} [DecidableEq α]
    (word : List (SignedDart α)) (e : α) :
    ((storedWord orientation word).map edgeOfDart).count e =
      (word.map edgeOfDart).count e := by
  cases orientation
  · rfl
  · rw [storedWord_true, map_edgeOfDart_inverseWord]
    exact (List.reverse_perm _).count_eq e
theorem freshEdge_not_mem_retainWord
    (P : FiniteCyclicPresentation) (word : List P.Dart) :
    freshEdge P ∉ (retainWord word).map edgeOfDart := by
  intro h
  rcases List.mem_map.mp h with ⟨d, hd, hedge⟩
  rcases List.mem_map.mp hd with ⟨old, hold, rfl⟩
  have hlast : (edgeOfDart old).castSucc ≠ freshEdge P := by
    exact P1.firstSubedge_ne_freshEdge (edgeOfDart old)
  exact hlast (P1.edgeOfDart_castSuccDart old ▸ hedge)
@[simp]
theorem pos_freshEdge_not_mem_retainWord
    (P : FiniteCyclicPresentation) (word : List P.Dart) :
    SignedDart.pos (freshEdge P) ∉ retainWord word := by
  intro h
  exact freshEdge_not_mem_retainWord P word
    (List.mem_map.mpr ⟨.pos (freshEdge P), h, rfl⟩)
@[simp]
theorem neg_freshEdge_not_mem_retainWord
    (P : FiniteCyclicPresentation) (word : List P.Dart) :
    SignedDart.neg (freshEdge P) ∉ retainWord word := by
  intro h
  exact freshEdge_not_mem_retainWord P word
    (List.mem_map.mpr ⟨.neg (freshEdge P), h, rfl⟩)
@[simp]
theorem pos_freshEdge_not_mem_inverse_retainWord
    (P : FiniteCyclicPresentation) (word : List P.Dart) :
    SignedDart.pos (freshEdge P) ∉ inverseWord (retainWord word) := by
  intro h
  have hedge :
      freshEdge P ∈ (inverseWord (retainWord word)).map edgeOfDart :=
    List.mem_map.mpr ⟨.pos (freshEdge P), h, rfl⟩
  rw [map_edgeOfDart_inverseWord] at hedge
  exact freshEdge_not_mem_retainWord P word (List.mem_reverse.mp hedge)
@[simp]
theorem neg_freshEdge_not_mem_inverse_retainWord
    (P : FiniteCyclicPresentation) (word : List P.Dart) :
    SignedDart.neg (freshEdge P) ∉ inverseWord (retainWord word) := by
  intro h
  have hedge :
      freshEdge P ∈ (inverseWord (retainWord word)).map edgeOfDart :=
    List.mem_map.mpr ⟨.neg (freshEdge P), h, rfl⟩
  rw [map_edgeOfDart_inverseWord] at hedge
  exact freshEdge_not_mem_retainWord P word (List.mem_reverse.mp hedge)
def selectedFreshDart (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    SignedDart (Fin (P.edgeCount + 1)) :=
  if cut.face.orientation then .neg (freshEdge P) else .pos (freshEdge P)
def rightFreshDart (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    SignedDart (Fin (P.edgeCount + 1)) :=
  (selectedFreshDart P cut).flip
theorem selectedBoundary_of_orientation_false
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (h : cut.face.orientation = false) :
    selectedBoundary P cut =
      retainWord cut.left ++ [.pos (freshEdge P)] := by
  simp [selectedBoundary, selectedOrientedBoundary, storedWord, h]
theorem selectedBoundary_of_orientation_true
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (h : cut.face.orientation = true) :
    selectedBoundary P cut =
      .neg (freshEdge P) :: inverseWord (retainWord cut.left) := by
  simp [selectedBoundary, selectedOrientedBoundary, storedWord, h,
    inverseWord, SignedDart.flip]
theorem rightBoundary_of_orientation_false
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (h : cut.face.orientation = false) :
    rightBoundary P cut =
      .neg (freshEdge P) :: retainWord cut.right := by
  simp [rightBoundary, rightOrientedBoundary, storedWord, h]
theorem rightBoundary_of_orientation_true
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (h : cut.face.orientation = true) :
    rightBoundary P cut =
      inverseWord (retainWord cut.right) ++ [.pos (freshEdge P)] := by
  simp [rightBoundary, rightOrientedBoundary, storedWord, h,
    inverseWord, SignedDart.flip]
@[simp]
theorem selectedBoundary_flip
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    selectedBoundary P cut.flip = rightBoundary P cut := by
  cases h : cut.face.orientation
  · have hflip : cut.flip.face.orientation = true := by
      simp [P2Cut.flip, OrientedFace.flip, h]
    rw [selectedBoundary_of_orientation_true P cut.flip hflip]
    rw [rightBoundary_of_orientation_false P cut h]
    simp [P2Cut.flip]
  · have hflip : cut.flip.face.orientation = false := by
      simp [P2Cut.flip, OrientedFace.flip, h]
    rw [selectedBoundary_of_orientation_false P cut.flip hflip]
    rw [rightBoundary_of_orientation_true P cut h]
    simp [P2Cut.flip]
@[simp]
theorem rightBoundary_flip
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    rightBoundary P cut.flip = selectedBoundary P cut := by
  simpa only [P2Cut.flip_flip] using
    (selectedBoundary_flip P cut.flip).symm
theorem selectedFreshDart_mem_selectedBoundary
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    selectedFreshDart P cut ∈ selectedBoundary P cut := by
  cases h : cut.face.orientation
  · rw [selectedBoundary_of_orientation_false P cut h]
    simp [selectedFreshDart, h]
  · rw [selectedBoundary_of_orientation_true P cut h]
    simp [selectedFreshDart, h]
theorem selectedFreshDart_not_mem_rightBoundary
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    selectedFreshDart P cut ∉ rightBoundary P cut := by
  cases h : cut.face.orientation
  · rw [rightBoundary_of_orientation_false P cut h]
    simp [selectedFreshDart, h]
  · rw [rightBoundary_of_orientation_true P cut h]
    simp [selectedFreshDart, h]
theorem rightFreshDart_mem_rightBoundary
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    rightFreshDart P cut ∈ rightBoundary P cut := by
  cases h : cut.face.orientation
  · rw [rightBoundary_of_orientation_false P cut h]
    simp [rightFreshDart, selectedFreshDart, h, SignedDart.flip]
  · rw [rightBoundary_of_orientation_true P cut h]
    simp [rightFreshDart, selectedFreshDart, h, SignedDart.flip]
theorem selectedFreshDart_not_mem_retainWord
    (P : FiniteCyclicPresentation) (cut : P2Cut P) (word : List P.Dart) :
    selectedFreshDart P cut ∉ retainWord word := by
  cases h : cut.face.orientation <;>
    simp [selectedFreshDart, h]
theorem rightFreshDart_not_mem_retainWord
    (P : FiniteCyclicPresentation) (cut : P2Cut P) (word : List P.Dart) :
    rightFreshDart P cut ∉ retainWord word := by
  cases h : cut.face.orientation <;>
    simp [rightFreshDart, selectedFreshDart, h, SignedDart.flip]
theorem faceEdgeMultiplicity_split_selected_castSucc
    (P : FiniteCyclicPresentation) (cut : P2Cut P) (e : P.Edge) :
    (split P cut).faceEdgeMultiplicity (oldFace P cut cut.face.face) e.castSucc =
      (cut.left.map edgeOfDart).count e := by
  unfold faceEdgeMultiplicity
  rw [split_boundary_selected]
  calc
    ((selectedBoundary P cut).map edgeOfDart).count e.castSucc =
        ((selectedOrientedBoundary P cut).map edgeOfDart).count e.castSucc :=
      count_storedWord cut.face.orientation _ _
    _ = (cut.left.map edgeOfDart).count e := by
      have hne : e.castSucc ≠ freshEdge P :=
        P1.firstSubedge_ne_freshEdge e
      have hne' : freshEdge P ≠ e.castSucc :=
        Ne.symm hne
      simp [selectedOrientedBoundary, edgeOfDart,
        count_retainWord_castSucc, hne']
theorem faceEdgeMultiplicity_split_right_castSucc
    (P : FiniteCyclicPresentation) (cut : P2Cut P) (e : P.Edge) :
    (split P cut).faceEdgeMultiplicity (rightFace P cut) e.castSucc =
      (cut.right.map edgeOfDart).count e := by
  unfold faceEdgeMultiplicity
  rw [split_boundary_right]
  calc
    ((rightBoundary P cut).map edgeOfDart).count e.castSucc =
        ((rightOrientedBoundary P cut).map edgeOfDart).count e.castSucc :=
      count_storedWord cut.face.orientation _ _
    _ = (cut.right.map edgeOfDart).count e := by
      have hne : e.castSucc ≠ freshEdge P :=
        P1.firstSubedge_ne_freshEdge e
      have hne' : freshEdge P ≠ e.castSucc :=
        Ne.symm hne
      simp [rightOrientedBoundary, edgeOfDart,
        count_retainWord_castSucc, hne']
theorem faceEdgeMultiplicity_split_old_of_ne
    (P : FiniteCyclicPresentation) (cut : P2Cut P) {f : P.Face}
    (h : f ≠ cut.face.face) (e : P.Edge) :
    (split P cut).faceEdgeMultiplicity (oldFace P cut f) e.castSucc =
      P.faceEdgeMultiplicity f e := by
  unfold faceEdgeMultiplicity
  rw [split_boundary_old_of_ne P cut h]
  exact count_retainWord_castSucc e (P.boundary f)
@[simp]
theorem faceEdgeMultiplicity_split_selected_freshEdge
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    (split P cut).faceEdgeMultiplicity (oldFace P cut cut.face.face)
      (freshEdge P) = 1 := by
  unfold faceEdgeMultiplicity
  rw [split_boundary_selected]
  calc
    ((selectedBoundary P cut).map edgeOfDart).count (freshEdge P) =
        ((selectedOrientedBoundary P cut).map edgeOfDart).count (freshEdge P) :=
      count_storedWord cut.face.orientation _ _
    _ = 1 := by
      have hzero :
          ((retainWord cut.left).map edgeOfDart).count (freshEdge P) = 0 :=
        List.count_eq_zero.mpr (freshEdge_not_mem_retainWord P cut.left)
      simp [selectedOrientedBoundary, edgeOfDart, hzero]
@[simp]
theorem faceEdgeMultiplicity_split_right_freshEdge
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    (split P cut).faceEdgeMultiplicity (rightFace P cut) (freshEdge P) = 1 := by
  unfold faceEdgeMultiplicity
  rw [split_boundary_right]
  calc
    ((rightBoundary P cut).map edgeOfDart).count (freshEdge P) =
        ((rightOrientedBoundary P cut).map edgeOfDart).count (freshEdge P) :=
      count_storedWord cut.face.orientation _ _
    _ = 1 := by
      have hzero :
          ((retainWord cut.right).map edgeOfDart).count (freshEdge P) = 0 :=
        List.count_eq_zero.mpr (freshEdge_not_mem_retainWord P cut.right)
      simp [rightOrientedBoundary, edgeOfDart, hzero]
theorem faceEdgeMultiplicity_split_old_freshEdge_of_ne
    (P : FiniteCyclicPresentation) (cut : P2Cut P) {f : P.Face}
    (h : f ≠ cut.face.face) :
    (split P cut).faceEdgeMultiplicity (oldFace P cut f) (freshEdge P) = 0 := by
  unfold faceEdgeMultiplicity
  rw [split_boundary_old_of_ne P cut h]
  exact List.count_eq_zero.mpr (freshEdge_not_mem_retainWord P (P.boundary f))
theorem faceEdgeMultiplicity_cut_eq_add
    (P : FiniteCyclicPresentation) (cut : P2Cut P) (e : P.Edge) :
    P.faceEdgeMultiplicity cut.face.face e =
      (cut.left.map edgeOfDart).count e +
        (cut.right.map edgeOfDart).count e := by
  have hrotation :=
    (cut.boundary_rotated.map edgeOfDart).perm.count_eq e
  calc
    P.faceEdgeMultiplicity cut.face.face e =
        ((P.orientedBoundary cut.face).map edgeOfDart).count e :=
      (P.orientedBoundary_edgeMultiplicity cut.face e).symm
    _ = (((cut.left ++ cut.right).map edgeOfDart).count e) :=
      hrotation
    _ = (cut.left.map edgeOfDart).count e +
        (cut.right.map edgeOfDart).count e := by
      simp
private theorem sum_replace_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (values : ι → ℕ) (selected : ι) (left right : ℕ)
    (hselected : values selected = left + right) :
    (∑ x, if x = selected then left else values x) + right =
      ∑ x, values x := by
  have hsum :
      (∑ x, if x = selected then left else values x) =
        left + ∑ x ∈ Finset.univ.erase selected, values x := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun x ↦ if x = selected then left else values x)
      (Finset.mem_univ selected)]
    simp only [if_pos]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    have hne : x ≠ selected :=
      Finset.ne_of_mem_erase hx
    simp [hne]
  rw [hsum]
  calc
    (left + ∑ x ∈ Finset.univ.erase selected, values x) + right =
        (left + right) + ∑ x ∈ Finset.univ.erase selected, values x := by
      omega
    _ = values selected + ∑ x ∈ Finset.univ.erase selected, values x := by
      rw [hselected]
    _ = ∑ x, values x :=
      Finset.add_sum_erase Finset.univ values (Finset.mem_univ selected)
theorem edgeMultiplicity_split_castSucc
    (P : FiniteCyclicPresentation) (cut : P2Cut P) (e : P.Edge) :
    P.edgeMultiplicity e =
      (split P cut).edgeMultiplicity e.castSucc := by
  unfold edgeMultiplicity
  have hreindex :
      (∑ q : (split P cut).Face,
          (split P cut).faceEdgeMultiplicity q e.castSucc) =
        ∑ q : Fin (P.faces.length + 1),
          (split P cut).faceEdgeMultiplicity (faceEquiv P cut q) e.castSucc :=
    (Fintype.sum_equiv (faceEquiv P cut)
      (fun q ↦ (split P cut).faceEdgeMultiplicity
        (faceEquiv P cut q) e.castSucc)
      (fun q ↦ (split P cut).faceEdgeMultiplicity q e.castSucc)
      (fun _ ↦ rfl)).symm
  rw [hreindex, Fin.sum_univ_castSucc]
  symm
  change
    (∑ f : P.Face,
      (split P cut).faceEdgeMultiplicity (oldFace P cut f) e.castSucc) +
        (split P cut).faceEdgeMultiplicity (rightFace P cut) e.castSucc =
      ∑ f : P.Face, P.faceEdgeMultiplicity f e
  rw [faceEdgeMultiplicity_split_right_castSucc]
  have hold :
      (∑ f : P.Face,
          (split P cut).faceEdgeMultiplicity (oldFace P cut f) e.castSucc) =
        ∑ f : P.Face,
          if f = cut.face.face then
            (cut.left.map edgeOfDart).count e
          else
            P.faceEdgeMultiplicity f e := by
    apply Finset.sum_congr rfl
    intro f hf
    by_cases hface : f = cut.face.face
    · subst f
      simp [faceEdgeMultiplicity_split_selected_castSucc]
    · simp [hface, faceEdgeMultiplicity_split_old_of_ne P cut hface]
  rw [hold]
  exact sum_replace_add
    (fun f ↦ P.faceEdgeMultiplicity f e) cut.face.face
    ((cut.left.map edgeOfDart).count e)
    ((cut.right.map edgeOfDart).count e)
    (faceEdgeMultiplicity_cut_eq_add P cut e)
@[simp]
theorem edgeMultiplicity_split_freshEdge
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    (split P cut).edgeMultiplicity (freshEdge P) = 2 := by
  unfold edgeMultiplicity
  have hreindex :
      (∑ q : (split P cut).Face,
          (split P cut).faceEdgeMultiplicity q (freshEdge P)) =
        ∑ q : Fin (P.faces.length + 1),
          (split P cut).faceEdgeMultiplicity
            (faceEquiv P cut q) (freshEdge P) :=
    (Fintype.sum_equiv (faceEquiv P cut)
      (fun q ↦ (split P cut).faceEdgeMultiplicity
        (faceEquiv P cut q) (freshEdge P))
      (fun q ↦ (split P cut).faceEdgeMultiplicity q (freshEdge P))
      (fun _ ↦ rfl)).symm
  rw [hreindex, Fin.sum_univ_castSucc]
  change
    (∑ f : P.Face,
      (split P cut).faceEdgeMultiplicity (oldFace P cut f) (freshEdge P)) +
        (split P cut).faceEdgeMultiplicity (rightFace P cut) (freshEdge P) = 2
  rw [faceEdgeMultiplicity_split_right_freshEdge]
  have hold :
      (∑ f : P.Face,
          (split P cut).faceEdgeMultiplicity
            (oldFace P cut f) (freshEdge P)) =
        ∑ f : P.Face, if f = cut.face.face then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro f hf
    by_cases hface : f = cut.face.face
    · subst f
      simp
    · simp [hface, faceEdgeMultiplicity_split_old_freshEdge_of_ne P cut hface]
  rw [hold]
  simp
@[simp]
theorem retainWord_isRotated_iff {n : ℕ}
    (left right : List (SignedDart (Fin n))) :
    (retainWord left).IsRotated (retainWord right) ↔
      left.IsRotated right := by
  constructor
  · intro h
    simpa only [contractWord_retainWord] using
      P1.contractWord_isRotated h
  · intro h
    simpa only [retainWord] using h.map P1.castSuccDart
theorem split_isSurfaceValid
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (h : P.IsSurfaceValid) :
    (split P cut).IsSurfaceValid := by
  refine ⟨⟨rightFace P cut⟩, ?_, ?_, ?_⟩
  · intro q
    rcases face_cases P cut q with ⟨f, rfl⟩ | rfl
    · by_cases hface : f = cut.face.face
      · subst f
        rw [split_boundary_selected]
        exact List.ne_nil_of_mem
          (selectedFreshDart_mem_selectedBoundary P cut)
      · rw [split_boundary_old_of_ne P cut hface]
        intro hnil
        exact h.2.1 f ((retainWord_eq_nil_iff (P.boundary f)).mp hnil)
    · rw [split_boundary_right]
      exact List.ne_nil_of_mem (rightFreshDart_mem_rightBoundary P cut)
  · intro q r hqr
    rcases face_cases P cut q with ⟨f, rfl⟩ | rfl
    · rcases face_cases P cut r with ⟨g, rfl⟩ | rfl
      · by_cases hf : f = cut.face.face
        · subst f
          by_cases hg : g = cut.face.face
          · subst g
            rfl
          · have hselected :
                selectedFreshDart P cut ∈
                  (split P cut).boundary
                    (oldFace P cut cut.face.face) := by
              rw [split_boundary_selected]
              exact selectedFreshDart_mem_selectedBoundary P cut
            have htarget := hqr.mem_iff.mp hselected
            rw [split_boundary_old_of_ne P cut hg] at htarget
            exact (selectedFreshDart_not_mem_retainWord
              P cut (P.boundary g) htarget).elim
        · by_cases hg : g = cut.face.face
          · subst g
            have hselected :
                selectedFreshDart P cut ∈
                  (split P cut).boundary
                    (oldFace P cut cut.face.face) := by
              rw [split_boundary_selected]
              exact selectedFreshDart_mem_selectedBoundary P cut
            have htarget := hqr.symm.mem_iff.mp hselected
            rw [split_boundary_old_of_ne P cut hf] at htarget
            exact (selectedFreshDart_not_mem_retainWord
              P cut (P.boundary f) htarget).elim
          · have hretained :
                (retainWord (P.boundary f)).IsRotated
                  (retainWord (P.boundary g)) := by
              rw [← split_boundary_old_of_ne P cut hf,
                ← split_boundary_old_of_ne P cut hg]
              exact hqr
            have hsource :=
              (retainWord_isRotated_iff (P.boundary f) (P.boundary g)).mp
                hretained
            have hfg := h.2.2.1 f g hsource
            subst g
            rfl
      · by_cases hf : f = cut.face.face
        · subst f
          have hselected :
              selectedFreshDart P cut ∈
                (split P cut).boundary
                  (oldFace P cut cut.face.face) := by
            rw [split_boundary_selected]
            exact selectedFreshDart_mem_selectedBoundary P cut
          have htarget := hqr.mem_iff.mp hselected
          rw [split_boundary_right] at htarget
          exact (selectedFreshDart_not_mem_rightBoundary P cut htarget).elim
        · have hright :
              rightFreshDart P cut ∈
                (split P cut).boundary (rightFace P cut) := by
            rw [split_boundary_right]
            exact rightFreshDart_mem_rightBoundary P cut
          have htarget := hqr.symm.mem_iff.mp hright
          rw [split_boundary_old_of_ne P cut hf] at htarget
          exact (rightFreshDart_not_mem_retainWord
            P cut (P.boundary f) htarget).elim
    · rcases face_cases P cut r with ⟨g, rfl⟩ | rfl
      · by_cases hg : g = cut.face.face
        · subst g
          have hselected :
              selectedFreshDart P cut ∈
                (split P cut).boundary
                  (oldFace P cut cut.face.face) := by
            rw [split_boundary_selected]
            exact selectedFreshDart_mem_selectedBoundary P cut
          have htarget := hqr.symm.mem_iff.mp hselected
          rw [split_boundary_right] at htarget
          exact (selectedFreshDart_not_mem_rightBoundary P cut htarget).elim
        · have hright :
              rightFreshDart P cut ∈
                (split P cut).boundary (rightFace P cut) := by
            rw [split_boundary_right]
            exact rightFreshDart_mem_rightBoundary P cut
          have htarget := hqr.mem_iff.mp hright
          rw [split_boundary_old_of_ne P cut hg] at htarget
          exact (rightFreshDart_not_mem_retainWord
            P cut (P.boundary g) htarget).elim
      · rfl
  · intro e
    change Fin (P.edgeCount + 1) at e
    refine Fin.lastCases ?_ (fun old ↦ ?_) e
    · exact Or.inr (by
        simpa only [freshEdge, P1.freshEdge] using
          edgeMultiplicity_split_freshEdge P cut)
    · have hmultiplicity := h.2.2.2 old
      rw [edgeMultiplicity_split_castSucc P cut old] at hmultiplicity
      exact hmultiplicity
end P2
namespace P2Subdivision
end P2Subdivision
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
end P1
end FiniteCyclicPresentation
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ClassificationOfSurfaces.DiskSquare -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
open Complex
open Metric Bornology Filter Set
open scoped Topology
namespace DiskSquare
def maxAbs (z : ℂ) : ℝ :=
  max |z.re| |z.im|
@[simp]
theorem maxAbs_zero : maxAbs 0 = 0 := by
  simp [maxAbs]
theorem maxAbs_nonneg (z : ℂ) : 0 ≤ maxAbs z :=
  le_max_of_le_left (abs_nonneg z.re)
theorem abs_re_le_maxAbs (z : ℂ) : |z.re| ≤ maxAbs z :=
  le_max_left _ _
theorem abs_im_le_maxAbs (z : ℂ) : |z.im| ≤ maxAbs z :=
  le_max_right _ _
theorem maxAbs_eq_zero_iff {z : ℂ} : maxAbs z = 0 ↔ z = 0 := by
  constructor
  · intro h
    apply Complex.ext
    · have hre : |z.re| = 0 :=
        le_antisymm (abs_re_le_maxAbs z |>.trans_eq h) (abs_nonneg _)
      simpa using abs_eq_zero.mp hre
    · have him : |z.im| = 0 :=
        le_antisymm (abs_im_le_maxAbs z |>.trans_eq h) (abs_nonneg _)
      simpa using abs_eq_zero.mp him
  · rintro rfl
    exact maxAbs_zero
theorem maxAbs_pos {z : ℂ} (hz : z ≠ 0) : 0 < maxAbs z :=
  (maxAbs_nonneg z).lt_of_ne fun h ↦ hz ((maxAbs_eq_zero_iff.mp h.symm))
theorem maxAbs_le_norm (z : ℂ) : maxAbs z ≤ ‖z‖ := by
  apply max_le
  · exact abs_re_le_norm z
  · exact abs_im_le_norm z
theorem maxAbs_smul_of_nonneg (c : ℝ) (hc : 0 ≤ c) (z : ℂ) :
    maxAbs (c • z) = c * maxAbs z := by
  simp only [maxAbs, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    abs_mul, abs_of_nonneg hc]
  by_cases h : |z.re| ≤ |z.im|
  · rw [max_eq_right h,
      max_eq_right (mul_le_mul_of_nonneg_left h hc)]
  · have h' : |z.im| ≤ |z.re| := le_of_not_ge h
    rw [max_eq_left h',
      max_eq_left (mul_le_mul_of_nonneg_left h' hc)]
theorem maxAbs_add_le (z w : ℂ) :
    maxAbs (z + w) ≤ maxAbs z + maxAbs w := by
  apply max_le
  · change |z.re + w.re| ≤ maxAbs z + maxAbs w
    exact (abs_add_le _ _).trans
      (add_le_add (abs_re_le_maxAbs z) (abs_re_le_maxAbs w))
  · change |z.im + w.im| ≤ maxAbs z + maxAbs w
    exact (abs_add_le _ _).trans
      (add_le_add (abs_im_le_maxAbs z) (abs_im_le_maxAbs w))
theorem maxAbs_div_of_pos (z : ℂ) {r : ℝ} (hr : 0 < r) :
    maxAbs (z / r) = maxAbs z / r := by
  simp only [maxAbs, Complex.div_ofReal_re, Complex.div_ofReal_im,
    abs_div, abs_of_pos hr, max_div_div_right hr.le]
theorem norm_le_sqrtTwo_mul_maxAbs (z : ℂ) :
    ‖z‖ ≤ Real.sqrt 2 * maxAbs z := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (maxAbs_nonneg _))]
  rw [Complex.sq_norm, Complex.normSq_apply, mul_pow]
  have hre := abs_re_le_maxAbs z
  have him := abs_im_le_maxAbs z
  have hreSq : z.re ^ 2 ≤ maxAbs z ^ 2 := by
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg z.re) (maxAbs_nonneg z)).2 hre
  have himSq : z.im ^ 2 ≤ maxAbs z ^ 2 := by
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg z.im) (maxAbs_nonneg z)).2 him
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith
def square : Set ℂ :=
  {z | maxAbs z ≤ 1}
def boundary : Set ℂ :=
  {z | maxAbs z = 1}
theorem continuous_maxAbs : Continuous maxAbs := by
  unfold maxAbs
  exact (Complex.continuous_re.abs.max Complex.continuous_im.abs)
theorem isClosed_square : IsClosed square := by
  exact isClosed_le continuous_maxAbs continuous_const
theorem zero_mem_square : (0 : ℂ) ∈ square := by
  simp [square]
theorem ball_zero_one_subset_square :
    Metric.ball (0 : ℂ) 1 ⊆ square := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact (maxAbs_le_norm z).trans hz.le
theorem square_mem_nhds_zero : square ∈ nhds (0 : ℂ) :=
  Filter.mem_of_superset (Metric.ball_mem_nhds 0 zero_lt_one)
    ball_zero_one_subset_square
theorem convex_square : Convex ℝ square := by
  intro x hx y hy a b ha hb hab
  change maxAbs x ≤ 1 at hx
  change maxAbs y ≤ 1 at hy
  change maxAbs (a • x + b • y) ≤ 1
  calc
    maxAbs (a • x + b • y) ≤ maxAbs (a • x) + maxAbs (b • y) :=
      maxAbs_add_le _ _
    _ = a * maxAbs x + b * maxAbs y := by
      rw [maxAbs_smul_of_nonneg a ha, maxAbs_smul_of_nonneg b hb]
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by linarith
theorem isBounded_square : IsBounded square := by
  apply Metric.isBounded_iff_subset_closedBall 0 |>.2
  refine ⟨Real.sqrt 2, ?_⟩
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_sqrtTwo_mul_maxAbs z).trans
    (mul_le_of_le_one_right (Real.sqrt_nonneg 2) hz)
theorem interior_square_nonempty : (interior square).Nonempty := by
  refine ⟨0, ?_⟩
  exact mem_interior_iff_mem_nhds.mpr square_mem_nhds_zero
theorem interior_square :
    interior square = {z | maxAbs z < 1} := by
  apply Set.Subset.antisymm
  · intro z hz
    by_contra hnot
    have hzMem : z ∈ square :=
      (interior_subset : interior square ⊆ square) hz
    have hzSquare : maxAbs z ≤ 1 := hzMem
    have hEq : maxAbs z = 1 :=
      le_antisymm hzSquare (le_of_not_gt hnot)
    have hscale : ∀ ε : ℝ, 0 < ε →
        (1 + ε) • z ∉ square := by
      intro ε hε
      change ¬maxAbs ((1 + ε) • z) ≤ 1
      have hpos : 0 ≤ 1 + ε := by linarith
      rw [maxAbs_smul_of_nonneg (1 + ε) hpos, hEq]
      linarith
    have hopen : square ∈ nhds z :=
      mem_interior_iff_mem_nhds.mp hz
    obtain ⟨ε, hε, hball⟩ :=
      Metric.mem_nhds_iff.mp hopen
    let δ : ℝ := min (ε / (2 * ‖z‖)) (1 / 2)
    have hzNorm : 0 < ‖z‖ := by
      have hz0 : z ≠ 0 := by
        intro hz
        subst z
        simp at hEq
      exact norm_pos_iff.mpr hz0
    have hδ : 0 < δ := by
      exact lt_min (div_pos hε (by positivity)) (by norm_num)
    have hdist : dist ((1 + δ) • z) z < ε := by
      rw [dist_eq, add_smul, one_smul,
        show z + δ • z - z = δ • z by abel, norm_smul,
        Real.norm_eq_abs, abs_of_pos hδ]
      have hδle : δ ≤ ε / (2 * ‖z‖) := min_le_left _ _
      have hnorm : δ * ‖z‖ ≤ ε / 2 := by
        calc
          δ * ‖z‖ ≤ (ε / (2 * ‖z‖)) * ‖z‖ :=
            mul_le_mul_of_nonneg_right hδle (norm_nonneg _)
          _ = ε / 2 := by field_simp
      linarith
    exact hscale δ hδ (hball hdist)
  · intro z hz
    apply mem_interior_iff_mem_nhds.mpr
    have hpre :
        {w : ℂ | maxAbs w < 1} ∈ nhds z :=
      (isOpen_lt continuous_maxAbs continuous_const).mem_nhds hz
    exact Filter.mem_of_superset hpre fun w hw ↦ by
      change maxAbs w ≤ 1
      exact hw.le
theorem frontier_square :
    frontier square = boundary := by
  rw [frontier, isClosed_square.closure_eq, interior_square]
  ext z
  simp only [square, boundary, Set.mem_sdiff, Set.mem_setOf_eq, not_lt]
  constructor
  · exact fun h ↦ le_antisymm h.1 h.2
  · intro h
    exact ⟨h.le, h.ge⟩
noncomputable def radialToBoundary (z : ℂ) (_hz : z ≠ 0) : ℂ :=
  z / maxAbs z
theorem radialToBoundary_maxAbs (z : ℂ) (hz : z ≠ 0) :
    maxAbs (radialToBoundary z hz) = 1 := by
  have hm : 0 < maxAbs z := maxAbs_pos hz
  unfold radialToBoundary
  rw [maxAbs_div_of_pos z hm]
  exact div_self hm.ne'
noncomputable def circleBoundaryHomeomorph : Circle ≃ₜ boundary where
  toFun z := ⟨radialToBoundary z z.coe_ne_zero,
    radialToBoundary_maxAbs z z.coe_ne_zero⟩
  invFun z :=
    ⟨z.1 / ‖z.1‖, by
      have hz0 : z.1 ≠ 0 := by
        intro h
        have := z.2
        simp [boundary, h, maxAbs] at this
      have hnorm : ‖z.1 / (‖z.1‖ : ℂ)‖ = 1 := by
        rw [norm_div, norm_real, Real.norm_eq_abs, abs_norm,
          div_self (norm_ne_zero_iff.mpr hz0)]
      simpa [Submonoid.unitSphere, mem_sphere_zero_iff_norm] using hnorm⟩
  left_inv := by
    intro z
    apply Circle.ext
    change
      (radialToBoundary (z : ℂ) z.coe_ne_zero) /
          ‖radialToBoundary (z : ℂ) z.coe_ne_zero‖ =
        z
    have hm : 0 < maxAbs (z : ℂ) := maxAbs_pos z.coe_ne_zero
    have hnorm :
        ‖radialToBoundary (z : ℂ) z.coe_ne_zero‖ =
          1 / maxAbs (z : ℂ) := by
      rw [radialToBoundary, norm_div, norm_real, Real.norm_eq_abs,
        abs_of_pos hm, z.norm_coe]
    rw [hnorm, radialToBoundary]
    push_cast
    field_simp [hm.ne']
  right_inv := by
    intro z
    apply Subtype.ext
    have hz0 : z.1 ≠ 0 := by
      intro hz
      have := z.2
      simp [boundary, hz, maxAbs] at this
    have hn : 0 < ‖z.1‖ := norm_pos_iff.mpr hz0
    have hm : maxAbs z.1 = 1 := z.2
    change
      (z.1 / (‖z.1‖ : ℂ)) /
          (maxAbs (z.1 / (‖z.1‖ : ℂ)) : ℂ) =
        z.1
    have hmax :
        maxAbs (z.1 / ‖z.1‖) = 1 / ‖z.1‖ := by
      rw [maxAbs_div_of_pos z.1 hn, hm]
    rw [hmax]
    push_cast
    field_simp [hn.ne']
  continuous_toFun := by
    apply continuous_induced_rng.2
    change Continuous (fun z : Circle ↦ (z : ℂ) / maxAbs (z : ℂ))
    exact continuous_subtype_val.div₀
      (Complex.continuous_ofReal.comp
        (continuous_maxAbs.comp continuous_subtype_val))
      fun z ↦ Complex.ofReal_ne_zero.mpr
        (maxAbs_pos (Circle.coe_ne_zero z)).ne'
  continuous_invFun := by
    apply continuous_induced_rng.2
    change Continuous (fun z : boundary ↦ z.1 / ‖z.1‖)
    exact continuous_subtype_val.div₀
      (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
      fun z ↦ Complex.ofReal_ne_zero.mpr <| by
        intro h
        have hz0 : z.1 = 0 := norm_eq_zero.mp h
        have := z.2
        simp [boundary, hz0, maxAbs] at this
theorem circleBoundaryHomeomorph_val (z : Circle) :
    (circleBoundaryHomeomorph z).1 =
      radialToBoundary z z.coe_ne_zero :=
  rfl
theorem exists_squareAmbientHomeomorph :
    ∃ h : ℂ ≃ₜ ℂ,
      h '' square = Metric.closedBall 0 1 ∧
      h '' boundary = Metric.sphere 0 1 := by
  obtain ⟨h, _hinterior, hclosure, hfrontier⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall
      convex_square interior_square_nonempty isBounded_square
  refine ⟨h, ?_, ?_⟩
  · simpa only [isClosed_square.closure_eq] using hclosure
  · simpa only [frontier_square] using hfrontier
noncomputable def squareAmbientHomeomorph : ℂ ≃ₜ ℂ :=
  Classical.choose exists_squareAmbientHomeomorph
theorem squareAmbientHomeomorph_image_square :
    squareAmbientHomeomorph '' square = Metric.closedBall 0 1 :=
  (Classical.choose_spec exists_squareAmbientHomeomorph).1
theorem squareAmbientHomeomorph_image_boundary :
    squareAmbientHomeomorph '' boundary = Metric.sphere 0 1 :=
  (Classical.choose_spec exists_squareAmbientHomeomorph).2
noncomputable def squareCellHomeomorph (n : ℕ) :
    square ≃ₜ PolygonCell n where
  toFun z :=
    ⟨squareAmbientHomeomorph z.1, by
      rw [← squareAmbientHomeomorph_image_square]
      exact ⟨z.1, z.2, rfl⟩⟩
  invFun z :=
    ⟨squareAmbientHomeomorph.symm z.val, by
      have hz :
          squareAmbientHomeomorph
              (squareAmbientHomeomorph.symm z.val) ∈
            squareAmbientHomeomorph '' square := by
        rw [squareAmbientHomeomorph_image_square]
        simpa using z.property
      rcases hz with ⟨w, hw, heq⟩
      exact squareAmbientHomeomorph.injective heq.symm ▸ hw⟩
  left_inv := by
    intro z
    apply Subtype.ext
    exact squareAmbientHomeomorph.symm_apply_apply z.1
  right_inv := by
    intro z
    apply PolygonCell.ext
    exact squareAmbientHomeomorph.apply_symm_apply z.val
  continuous_toFun := by
    apply continuous_induced_rng.2
    exact squareAmbientHomeomorph.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply continuous_induced_rng.2
    exact squareAmbientHomeomorph.symm.continuous.comp PolygonCell.continuous_val
noncomputable def boundaryCircleHomeomorph :
    boundary ≃ₜ Circle where
  toFun z :=
    ⟨squareAmbientHomeomorph z.1, by
      change squareAmbientHomeomorph z.1 ∈ Metric.sphere 0 1
      rw [← squareAmbientHomeomorph_image_boundary]
      exact ⟨z.1, z.2, rfl⟩⟩
  invFun z :=
    ⟨squareAmbientHomeomorph.symm z, by
      have hz :
          squareAmbientHomeomorph (squareAmbientHomeomorph.symm z) ∈
            squareAmbientHomeomorph '' boundary := by
        rw [squareAmbientHomeomorph_image_boundary]
        simpa only [Metric.mem_sphere,dist_zero_right,Homeomorph.apply_symm_apply] using Circle.norm_coe z
      rcases hz with ⟨w, hw, heq⟩
      exact squareAmbientHomeomorph.injective heq.symm ▸ hw⟩
  left_inv := by
    intro z
    apply Subtype.ext
    exact squareAmbientHomeomorph.symm_apply_apply z.1
  right_inv := by
    intro z
    apply Circle.ext
    exact squareAmbientHomeomorph.apply_symm_apply z
  continuous_toFun := by
    apply continuous_induced_rng.2
    exact squareAmbientHomeomorph.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply continuous_induced_rng.2
    exact squareAmbientHomeomorph.symm.continuous.comp continuous_subtype_val
def boundaryInclusion : C(boundary, square) where
  toFun z := ⟨z.1, z.2.le⟩
  continuous_toFun := continuous_induced_rng.2 continuous_subtype_val
theorem squareCellHomeomorph_boundary (n : ℕ) (z : boundary) :
    squareCellHomeomorph n (boundaryInclusion z) =
      PolygonCell.ofCircle n (boundaryCircleHomeomorph z) := by
  apply PolygonCell.ext
  rfl
noncomputable def cellSquareHomeomorph {n : ℕ}
    (b : Circle ≃ₜ boundary) :
    PolygonCell n ≃ₜ square :=
  (PolygonCell.radialHomeomorph
      (b.trans boundaryCircleHomeomorph)).trans
    (squareCellHomeomorph n).symm
theorem cellSquareHomeomorph_ofCircle {n : ℕ}
    (b : Circle ≃ₜ boundary) (z : Circle) :
    cellSquareHomeomorph b (PolygonCell.ofCircle n z) =
      boundaryInclusion (b z) := by
  apply (squareCellHomeomorph n).injective
  rw [cellSquareHomeomorph, Homeomorph.trans_apply,
    Homeomorph.apply_symm_apply, PolygonCell.radialHomeomorph_ofCircle,
    squareCellHomeomorph_boundary]
  rfl
def finalSideWeights (l : ℕ) : List ℕ :=
  List.replicate l 3 ++ [l]
def firstSideWeights (r : ℕ) : List ℕ :=
  r :: List.replicate r 3
theorem finalSideWeights_length (l : ℕ) :
    (finalSideWeights l).length = l + 1 := by
  simp [finalSideWeights]
theorem firstSideWeights_length (r : ℕ) :
    (firstSideWeights r).length = r + 1 := by
  simp [firstSideWeights]
@[simp]
theorem finalSideWeights_sum (l : ℕ) :
    (finalSideWeights l).sum = 4 * l := by
  simp [finalSideWeights]
  omega
@[simp]
theorem firstSideWeights_sum (r : ℕ) :
    (firstSideWeights r).sum = 4 * r := by
  simp [firstSideWeights]
  omega
theorem finalSideWeights_positive {l : ℕ} (hl : 0 < l) :
    WeightedCircle.Positive (finalSideWeights l) := by
  intro w hw
  simp only [finalSideWeights, List.mem_append, List.mem_replicate,
    List.mem_singleton] at hw
  rcases hw with ⟨_hl, rfl⟩ | rfl <;> omega
theorem firstSideWeights_positive {r : ℕ} (hr : 0 < r) :
    WeightedCircle.Positive (firstSideWeights r) := by
  intro w hw
  simp only [firstSideWeights, List.mem_cons, List.mem_replicate] at hw
  rcases hw with rfl | ⟨_hr, rfl⟩ <;> omega
theorem finalSideWeights_ne_nil {l : ℕ} (_hl : 0 < l) :
    finalSideWeights l ≠ [] := by
  simpa only [List.ne_nil_iff_length_pos, finalSideWeights_length] using
    Nat.succ_pos l
theorem firstSideWeights_ne_nil {r : ℕ} (_hr : 0 < r) :
    firstSideWeights r ≠ [] := by
  simp [firstSideWeights]
noncomputable def quarterRotation : Circle ≃ₜ Circle :=
  Homeomorph.mulLeft (Circle.exp (Real.pi / 4))
noncomputable def finalSideBoundaryHomeomorph (l : ℕ) (hl : 0 < l) :
    Circle ≃ₜ boundary :=
  (WeightedCircle.circleHomeomorph
      (finalSideWeights l) (finalSideWeights_positive hl)
      (finalSideWeights_ne_nil hl)).trans
    (quarterRotation.trans circleBoundaryHomeomorph)
noncomputable def firstSideBoundaryHomeomorph (r : ℕ) (hr : 0 < r) :
    Circle ≃ₜ boundary :=
  (WeightedCircle.circleHomeomorph
      (firstSideWeights r) (firstSideWeights_positive hr)
      (firstSideWeights_ne_nil hr)).trans
    ((Homeomorph.inv Circle).trans
      (quarterRotation.trans circleBoundaryHomeomorph))
theorem abs_sin_le_cos_of_mem_Icc
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4)) :
    |Real.sin θ| ≤ Real.cos θ := by
  have hquarter : Real.pi / 4 ≤ Real.pi / 2 := by
    linarith [Real.pi_pos]
  have hhalf : -(Real.pi / 2) ≤ -(Real.pi / 4) := by
    linarith [Real.pi_pos]
  by_cases hnonneg : 0 ≤ θ
  · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      hnonneg (hθ.2.trans (by linarith [Real.pi_pos])))]
    rw [← Real.sin_pi_div_two_sub]
    have horder : θ ≤ Real.pi / 2 - θ := by
      linear_combination 2 * hθ.2
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
    · exact horder
  · have hθnonpos : θ ≤ 0 := le_of_not_ge hnonneg
    have hsinNonpos : Real.sin θ ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le hθnonpos
        (by linarith [hθ.1, Real.pi_pos])
    have hsin :
        |Real.sin θ| = Real.sin (-θ) := by
      rw [Real.sin_neg, abs_of_nonpos hsinNonpos]
    rw [hsin, ← Real.cos_neg θ]
    rw [← Real.sin_pi_div_two_sub]
    have hnegLe : -θ ≤ Real.pi / 4 := by
      linarith [hθ.1]
    have horder : -θ ≤ Real.pi / 2 - (-θ) := by
      linear_combination 2 * hnegLe
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
    · exact horder
theorem radialToBoundary_re_eq_one_of_angle
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4)) :
    (radialToBoundary (Circle.exp θ) (Circle.exp θ).coe_ne_zero).re = 1 := by
  have hcos : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos],
      by linarith [hθ.2, Real.pi_pos]⟩
  have hmax :
      maxAbs (Circle.exp θ : ℂ) = Real.cos θ := by
    simp only [maxAbs, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, abs_of_nonneg hcos]
    exact max_eq_left (abs_sin_le_cos_of_mem_Icc hθ)
  have hcosPos : 0 < Real.cos θ := by
    have hsqrt : 0 < Real.sqrt 2 / 2 := by positivity
    have hcosQuarter : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 :=
      Real.cos_pi_div_four
    by_cases hθnonneg : 0 ≤ θ
    · have hle : θ ≤ Real.pi / 4 := hθ.2
      exact (hcosQuarter ▸ hsqrt).trans_le
        (Real.cos_le_cos_of_nonneg_of_le_pi hθnonneg
          (by linarith [Real.pi_pos]) hle)
    · have hneg : 0 ≤ -θ := by linarith
      have hle : -θ ≤ Real.pi / 4 := by linarith [hθ.1]
      rw [← Real.cos_neg θ]
      exact (hcosQuarter ▸ hsqrt).trans_le
        (Real.cos_le_cos_of_nonneg_of_le_pi hneg
          (by linarith [Real.pi_pos]) hle)
  unfold radialToBoundary
  rw [Complex.div_ofReal_re, hmax]
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  exact div_self hcosPos.ne'
theorem finalSideWeights_take_last (l : ℕ) :
    (finalSideWeights l).take l = List.replicate l 3 := by
  simp [finalSideWeights]
theorem finalSideWeights_get_last (l : ℕ) :
    (finalSideWeights l).get
        ⟨l, by simp only [finalSideWeights_length]; omega⟩ = l := by
  simp [finalSideWeights]
theorem firstSideWeights_get_zero (r : ℕ) :
    (firstSideWeights r).get
        ⟨0, by simp only [firstSideWeights_length]; omega⟩ = r := by
  simp [firstSideWeights]
theorem finalSideWeightedCircle_apply
    (l : ℕ) (hl : 0 < l) (t : unitInterval) :
    WeightedCircle.circleHomeomorph
        (finalSideWeights l) (finalSideWeights_positive hl)
        (finalSideWeights_ne_nil hl)
        (Circle.exp (PolygonCell.sideAngle (Fin.last l) t)) =
      Circle.exp
        (2 * Real.pi / (4 * l) *
          (3 * l + l * (t : ℝ))) := by
  let i :
      Fin (finalSideWeights l).length :=
    ⟨l, by simp only [finalSideWeights_length]; omega⟩
  have h :=
    WeightedCircle.circleHomeomorph_exp_index_add'
      (finalSideWeights l) (finalSideWeights_positive hl)
      (finalSideWeights_ne_nil hl) i t
  rw [show PolygonCell.sideAngle (Fin.last l) t =
      2 * Real.pi / (finalSideWeights l).length *
        ((i : ℝ) + (t : ℝ)) by
    unfold PolygonCell.sideAngle
    simp only [Fin.val_last, i, finalSideWeights_length]
    ring]
  rw [h]
  congr 1
  simp only [finalSideWeights_sum, finalSideWeights_get_last,
    i, finalSideWeights_take_last, List.sum_replicate,
    nsmul_eq_mul]
  push_cast
  ring
theorem firstSideWeightedCircle_apply
    (r : ℕ) (hr : 0 < r) (t : unitInterval) :
    WeightedCircle.circleHomeomorph
        (firstSideWeights r) (firstSideWeights_positive hr)
        (firstSideWeights_ne_nil hr)
        (Circle.exp (PolygonCell.sideAngle (0 : Fin (r + 1)) t)) =
      Circle.exp
        (2 * Real.pi / (4 * r) * (r * (t : ℝ))) := by
  let i :
      Fin (firstSideWeights r).length :=
    ⟨0, by simp only [firstSideWeights_length]; omega⟩
  have h :=
    WeightedCircle.circleHomeomorph_exp_index_add'
      (firstSideWeights r) (firstSideWeights_positive hr)
      (firstSideWeights_ne_nil hr) i t
  rw [show PolygonCell.sideAngle (0 : Fin (r + 1)) t =
      2 * Real.pi / (firstSideWeights r).length *
        ((i : ℝ) + (t : ℝ)) by
    unfold PolygonCell.sideAngle
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, i,
      firstSideWeights_length]
    ring]
  rw [h]
  congr 1
  simp only [firstSideWeights_sum, firstSideWeights_get_zero,
    i, List.take_zero, List.sum_nil, Nat.cast_zero,
    zero_add]
  push_cast
  ring
theorem finalSideBoundaryHomeomorph_apply
    (l : ℕ) (hl : 0 < l) (t : unitInterval) :
    finalSideBoundaryHomeomorph l hl
        (Circle.exp (PolygonCell.sideAngle (Fin.last l) t)) =
      circleBoundaryHomeomorph
        (Circle.exp
          (-(Real.pi / 4) + Real.pi / 2 * (t : ℝ))) := by
  change
    circleBoundaryHomeomorph
        (quarterRotation
          (WeightedCircle.circleHomeomorph
            (finalSideWeights l) (finalSideWeights_positive hl)
            (finalSideWeights_ne_nil hl)
            (Circle.exp (PolygonCell.sideAngle (Fin.last l) t)))) =
      _
  rw [finalSideWeightedCircle_apply l hl t]
  apply congrArg circleBoundaryHomeomorph
  change
    Circle.exp (Real.pi / 4) *
        Circle.exp
          (2 * Real.pi / (4 * l) *
            (3 * l + l * (t : ℝ))) =
      Circle.exp
        (-(Real.pi / 4) + Real.pi / 2 * (t : ℝ))
  rw [← Circle.exp_add]
  apply Circle.exp_eq_exp.mpr
  refine ⟨1, ?_⟩
  have hlReal : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  push_cast
  field_simp [hlReal]
  ring
theorem firstSideBoundaryHomeomorph_apply
    (r : ℕ) (hr : 0 < r) (t : unitInterval) :
    firstSideBoundaryHomeomorph r hr
        (Circle.exp (PolygonCell.sideAngle (0 : Fin (r + 1)) t)) =
      circleBoundaryHomeomorph
        (Circle.exp
          (Real.pi / 4 - Real.pi / 2 * (t : ℝ))) := by
  change
    circleBoundaryHomeomorph
        (quarterRotation
          ((Homeomorph.inv Circle)
            (WeightedCircle.circleHomeomorph
              (firstSideWeights r) (firstSideWeights_positive hr)
              (firstSideWeights_ne_nil hr)
              (Circle.exp
                (PolygonCell.sideAngle (0 : Fin (r + 1)) t))))) =
      _
  rw [firstSideWeightedCircle_apply r hr t]
  apply congrArg circleBoundaryHomeomorph
  change
    Circle.exp (Real.pi / 4) *
        (Circle.exp
          (2 * Real.pi / (4 * r) * (r * (t : ℝ))))⁻¹ =
      Circle.exp
        (Real.pi / 4 - Real.pi / 2 * (t : ℝ))
  rw [← Circle.exp_neg, ← Circle.exp_add]
  congr 1
  have hrReal : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp [hrReal]
  ring
theorem finalSide_eq_firstSide_symm
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) (t : unitInterval) :
    finalSideBoundaryHomeomorph l hl
        (Circle.exp (PolygonCell.sideAngle (Fin.last l) t)) =
      firstSideBoundaryHomeomorph r hr
        (Circle.exp
          (PolygonCell.sideAngle (0 : Fin (r + 1))
            (unitInterval.symm t))) := by
  rw [finalSideBoundaryHomeomorph_apply,
    firstSideBoundaryHomeomorph_apply]
  apply congrArg circleBoundaryHomeomorph
  apply Circle.exp_eq_exp.mpr
  refine ⟨0, ?_⟩
  simp only [unitInterval.coe_symm_eq, Int.cast_zero, zero_mul, add_zero]
  ring
theorem finalSideBoundaryHomeomorph_re
    (l : ℕ) (hl : 0 < l) (t : unitInterval) :
    (finalSideBoundaryHomeomorph l hl
      (Circle.exp (PolygonCell.sideAngle (Fin.last l) t))).1.re = 1 := by
  rw [finalSideBoundaryHomeomorph_apply]
  rw [circleBoundaryHomeomorph_val]
  apply radialToBoundary_re_eq_one_of_angle
  constructor <;> nlinarith [t.property.1, t.property.2, Real.pi_pos]
theorem firstSideBoundaryHomeomorph_re
    (r : ℕ) (hr : 0 < r) (t : unitInterval) :
    (firstSideBoundaryHomeomorph r hr
      (Circle.exp
        (PolygonCell.sideAngle (0 : Fin (r + 1)) t))).1.re = 1 := by
  rw [firstSideBoundaryHomeomorph_apply]
  rw [circleBoundaryHomeomorph_val]
  apply radialToBoundary_re_eq_one_of_angle
  constructor <;> nlinarith [t.property.1, t.property.2, Real.pi_pos]
noncomputable def finalSideCellHomeomorph (l : ℕ) (hl : 0 < l) :
    PolygonCell (l + 1) ≃ₜ square :=
  cellSquareHomeomorph (finalSideBoundaryHomeomorph l hl)
noncomputable def firstSideCellHomeomorph (r : ℕ) (hr : 0 < r) :
    PolygonCell (r + 1) ≃ₜ square :=
  cellSquareHomeomorph (firstSideBoundaryHomeomorph r hr)
@[simp]
theorem finalSideCellHomeomorph_side
    (l : ℕ) (hl : 0 < l) (t : unitInterval) :
    finalSideCellHomeomorph l hl
        (PolygonCell.side (Fin.last l) t) =
      boundaryInclusion
        (finalSideBoundaryHomeomorph l hl
          (Circle.exp (PolygonCell.sideAngle (Fin.last l) t))) := by
  exact cellSquareHomeomorph_ofCircle
    (finalSideBoundaryHomeomorph l hl)
    (Circle.exp (PolygonCell.sideAngle (Fin.last l) t))
@[simp]
theorem firstSideCellHomeomorph_side
    (r : ℕ) (hr : 0 < r) (t : unitInterval) :
    firstSideCellHomeomorph r hr
        (PolygonCell.side (0 : Fin (r + 1)) t) =
      boundaryInclusion
        (firstSideBoundaryHomeomorph r hr
          (Circle.exp
            (PolygonCell.sideAngle (0 : Fin (r + 1)) t))) := by
  exact cellSquareHomeomorph_ofCircle
    (firstSideBoundaryHomeomorph r hr)
    (Circle.exp (PolygonCell.sideAngle (0 : Fin (r + 1)) t))
theorem finalSideCell_eq_firstSideCell_symm
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) (t : unitInterval) :
    (finalSideCellHomeomorph l hl
        (PolygonCell.side (Fin.last l) t)).1 =
      (firstSideCellHomeomorph r hr
        (PolygonCell.side (0 : Fin (r + 1))
          (unitInterval.symm t))).1 := by
  rw [finalSideCellHomeomorph_side, firstSideCellHomeomorph_side]
  exact congrArg (fun z : boundary ↦ z.1)
    (finalSide_eq_firstSide_symm l r hl hr t)
theorem finalSideCellHomeomorph_side_re
    (l : ℕ) (hl : 0 < l) (t : unitInterval) :
    (finalSideCellHomeomorph l hl
      (PolygonCell.side (Fin.last l) t)).1.re = 1 := by
  rw [finalSideCellHomeomorph_side]
  exact finalSideBoundaryHomeomorph_re l hl t
theorem firstSideCellHomeomorph_side_re
    (r : ℕ) (hr : 0 < r) (t : unitInterval) :
    (firstSideCellHomeomorph r hr
      (PolygonCell.side (0 : Fin (r + 1)) t)).1.re = 1 := by
  rw [firstSideCellHomeomorph_side]
  exact firstSideBoundaryHomeomorph_re r hr t
@[simp]
theorem finalSideBoundaryHomeomorph_zero_im
    (l : ℕ) (hl : 0 < l) :
    (finalSideBoundaryHomeomorph l hl
      (Circle.exp
        (PolygonCell.sideAngle (Fin.last l) 0))).1.im = -1 := by
  rw [finalSideBoundaryHomeomorph_apply]
  rw [circleBoundaryHomeomorph_val]
  change
    (radialToBoundary
      (Circle.exp (-(Real.pi / 4) + Real.pi / 2 * (0 : ℝ)))
      _).im = -1
  unfold radialToBoundary
  rw [Complex.div_ofReal_im]
  simp only [mul_zero, add_zero, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
    Real.sin_neg, Real.sin_pi_div_four, maxAbs]
  rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg,
    Real.cos_pi_div_four]
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hhalf : 0 < Real.sqrt 2 / 2 := div_pos hsqrt (by norm_num)
  rw [abs_of_pos hhalf, abs_neg, abs_of_pos hhalf, max_self]
  field_simp [hsqrt.ne']
@[simp]
theorem finalSideBoundaryHomeomorph_one_im
    (l : ℕ) (hl : 0 < l) :
    (finalSideBoundaryHomeomorph l hl
      (Circle.exp
        (PolygonCell.sideAngle (Fin.last l) 1))).1.im = 1 := by
  rw [finalSideBoundaryHomeomorph_apply]
  rw [circleBoundaryHomeomorph_val]
  change
    (radialToBoundary
      (Circle.exp (-(Real.pi / 4) + Real.pi / 2 * (1 : ℝ)))
      _).im = 1
  unfold radialToBoundary
  rw [Complex.div_ofReal_im]
  simp only [mul_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hangle :
      -(Real.pi / 4) + Real.pi / 2 = Real.pi / 4 := by ring
  rw [hangle, Real.sin_pi_div_four]
  simp only [maxAbs, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hhalf : 0 < Real.sqrt 2 / 2 := div_pos hsqrt (by norm_num)
  rw [abs_of_pos hhalf, max_self]
  field_simp [hsqrt.ne']
theorem exists_finalSideCellHomeomorph_side_of_re_eq_one
    (l : ℕ) (hl : 0 < l) (z : square) (hz : z.1.re = 1) :
    ∃ t : unitInterval,
      finalSideCellHomeomorph l hl
        (PolygonCell.side (Fin.last l) t) = z := by
  have hzIm : z.1.im ∈ Set.Icc (-1 : ℝ) 1 := by
    have him := abs_im_le_maxAbs z.1 |>.trans z.2
    rw [abs_le] at him
    exact him
  let seamIm : unitInterval → ℝ := fun t ↦
    (finalSideCellHomeomorph l hl
      (PolygonCell.side (Fin.last l) t)).1.im
  have hcontinuous : Continuous seamIm := by
    dsimp [seamIm]
    fun_prop
  have hzero : seamIm 0 = -1 := by
    dsimp [seamIm]
    rw [finalSideCellHomeomorph_side]
    exact finalSideBoundaryHomeomorph_zero_im l hl
  have hone : seamIm 1 = 1 := by
    dsimp [seamIm]
    rw [finalSideCellHomeomorph_side]
    exact finalSideBoundaryHomeomorph_one_im l hl
  have hrange : z.1.im ∈ Set.range seamIm := by
    apply (intermediate_value_univ (0 : unitInterval) 1 hcontinuous)
    simpa only [hzero, hone] using hzIm
  rcases hrange with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  apply Subtype.ext
  apply Complex.ext
  · exact (finalSideCellHomeomorph_side_re l hl t).trans hz.symm
  · exact ht
theorem exists_firstSideCellHomeomorph_side_of_re_eq_one
    (r : ℕ) (hr : 0 < r) (z : square) (hz : z.1.re = 1) :
    ∃ t : unitInterval,
      firstSideCellHomeomorph r hr
        (PolygonCell.side (0 : Fin (r + 1)) t) = z := by
  obtain ⟨t, ht⟩ :=
    exists_finalSideCellHomeomorph_side_of_re_eq_one r hr z hz
  refine ⟨unitInterval.symm t, ?_⟩
  apply Subtype.ext
  exact (finalSideCell_eq_firstSideCell_symm r r hr hr t).symm.trans
    (congrArg Subtype.val ht)
noncomputable def leftPlacement : C(square, square) where
  toFun z :=
    ⟨Complex.mk ((z.1.re - 1) / 2) z.1.im, by
      change max |(z.1.re - 1) / 2| |z.1.im| ≤ 1
      have hre := abs_re_le_maxAbs z.1 |>.trans z.2
      have him := abs_im_le_maxAbs z.1 |>.trans z.2
      rw [abs_le] at hre him
      apply max_le
      · rw [abs_le]
        constructor <;> linarith [hre.1, hre.2]
      · exact (abs_le.mpr him)⟩
  continuous_toFun := by
    apply continuous_induced_rng.2
    change Continuous (fun z : square ↦
      Complex.mk ((z.1.re - 1) / 2) z.1.im)
    have hre : Continuous (fun z : square ↦ (z.1.re - 1) / 2) := by
      fun_prop
    have him : Continuous (fun z : square ↦ z.1.im) :=
      Complex.continuous_im.comp continuous_subtype_val
    convert
      (Complex.continuous_ofReal.comp hre).add
        ((Complex.continuous_ofReal.comp him).mul
          (continuous_const : Continuous (fun _ : square ↦ Complex.I))) using 1
    funext z
    apply Complex.ext <;> simp
noncomputable def rightPlacement : C(square, square) where
  toFun z :=
    ⟨Complex.mk ((1 - z.1.re) / 2) z.1.im, by
      change max |(1 - z.1.re) / 2| |z.1.im| ≤ 1
      have hre := abs_re_le_maxAbs z.1 |>.trans z.2
      have him := abs_im_le_maxAbs z.1 |>.trans z.2
      rw [abs_le] at hre him
      apply max_le
      · rw [abs_le]
        constructor <;> linarith [hre.1, hre.2]
      · exact (abs_le.mpr him)⟩
  continuous_toFun := by
    apply continuous_induced_rng.2
    change Continuous (fun z : square ↦
      Complex.mk ((1 - z.1.re) / 2) z.1.im)
    have hre : Continuous (fun z : square ↦ (1 - z.1.re) / 2) := by
      fun_prop
    have him : Continuous (fun z : square ↦ z.1.im) :=
      Complex.continuous_im.comp continuous_subtype_val
    convert
      (Complex.continuous_ofReal.comp hre).add
        ((Complex.continuous_ofReal.comp him).mul
          (continuous_const : Continuous (fun _ : square ↦ Complex.I))) using 1
    funext z
    apply Complex.ext <;> simp
@[simp]
theorem leftPlacement_re (z : square) :
    (leftPlacement z).1.re = (z.1.re - 1) / 2 :=
  rfl
@[simp]
theorem leftPlacement_im (z : square) :
    (leftPlacement z).1.im = z.1.im :=
  rfl
@[simp]
theorem rightPlacement_re (z : square) :
    (rightPlacement z).1.re = (1 - z.1.re) / 2 :=
  rfl
@[simp]
theorem rightPlacement_im (z : square) :
    (rightPlacement z).1.im = z.1.im :=
  rfl
theorem leftPlacement_injective : Function.Injective leftPlacement := by
  intro z w h
  apply Subtype.ext
  apply Complex.ext
  · have hre := congrArg (fun q : square ↦ q.1.re) h
    simp only [leftPlacement_re] at hre
    linarith
  · simpa only [leftPlacement_im] using
      congrArg (fun q : square ↦ q.1.im) h
theorem rightPlacement_injective : Function.Injective rightPlacement := by
  intro z w h
  apply Subtype.ext
  apply Complex.ext
  · have hre := congrArg (fun q : square ↦ q.1.re) h
    simp only [rightPlacement_re] at hre
    linarith
  · simpa only [rightPlacement_im] using
      congrArg (fun q : square ↦ q.1.im) h
theorem leftPlacement_re_nonpos (z : square) :
    (leftPlacement z).1.re ≤ 0 := by
  have hre := abs_re_le_maxAbs z.1 |>.trans z.2
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (le_trans (le_abs_self _) hre)) (by norm_num)
theorem rightPlacement_re_nonneg (z : square) :
    0 ≤ (rightPlacement z).1.re := by
  have hre := abs_re_le_maxAbs z.1 |>.trans z.2
  exact div_nonneg (sub_nonneg.mpr (le_trans (le_abs_self _) hre))
    (by norm_num)
theorem leftPlacement_eq_rightPlacement_of_re_eq_one
    (z w : square) (hreZ : z.1.re = 1) (hreW : w.1.re = 1)
    (him : z.1.im = w.1.im) :
    leftPlacement z = rightPlacement w := by
  apply Subtype.ext
  apply Complex.ext <;> simp [hreZ, hreW, him]
theorem exists_leftPlacement_of_re_nonpos
    (z : square) (hz : z.1.re ≤ 0) :
    ∃ w : square, leftPlacement w = z := by
  let w : ℂ := Complex.mk (2 * z.1.re + 1) z.1.im
  have hw : w ∈ square := by
    change max |2 * z.1.re + 1| |z.1.im| ≤ 1
    have hre := abs_re_le_maxAbs z.1 |>.trans z.2
    have him := abs_im_le_maxAbs z.1 |>.trans z.2
    rw [abs_le] at hre him
    apply max_le
    · rw [abs_le]
      constructor <;> linarith [hre.1, hz]
    · exact abs_le.mpr him
  refine ⟨⟨w, hw⟩, ?_⟩
  apply Subtype.ext
  apply Complex.ext <;> simp [w]
theorem exists_rightPlacement_of_re_nonneg
    (z : square) (hz : 0 ≤ z.1.re) :
    ∃ w : square, rightPlacement w = z := by
  let w : ℂ := Complex.mk (1 - 2 * z.1.re) z.1.im
  have hw : w ∈ square := by
    change max |1 - 2 * z.1.re| |z.1.im| ≤ 1
    have hre := abs_re_le_maxAbs z.1 |>.trans z.2
    have him := abs_im_le_maxAbs z.1 |>.trans z.2
    rw [abs_le] at hre him
    apply max_le
    · rw [abs_le]
      constructor <;> linarith [hre.2, hz]
    · exact abs_le.mpr him
  refine ⟨⟨w, hw⟩, ?_⟩
  apply Subtype.ext
  apply Complex.ext <;> simp [w]
theorem leftPlacement_or_rightPlacement (z : square) :
    (∃ w : square, leftPlacement w = z) ∨
      (∃ w : square, rightPlacement w = z) := by
  rcases le_total z.1.re 0 with h | h
  · exact Or.inl (exists_leftPlacement_of_re_nonpos z h)
  · exact Or.inr (exists_rightPlacement_of_re_nonneg z h)
abbrev SquarePair :=
  Sum square square
inductive SeamGenerator : SquarePair → SquarePair → Prop
  | glue (z w : square) (hz : z.1.re = 1) (hw : w.1.re = 1)
      (him : z.1.im = w.1.im) :
      SeamGenerator (.inl z) (.inr w)
abbrev seamSetoid : Setoid SquarePair :=
  Relation.EqvGen.setoid SeamGenerator
abbrev SquareGluing :=
  Quotient seamSetoid
noncomputable def squarePairMerge : SquarePair → square :=
  Sum.elim leftPlacement rightPlacement
theorem continuous_squarePairMerge :
    Continuous squarePairMerge :=
  leftPlacement.continuous.sumElim rightPlacement.continuous
theorem squarePairMerge_eq_of_seamGenerator
    {x y : SquarePair} (hxy : SeamGenerator x y) :
    squarePairMerge x = squarePairMerge y := by
  cases hxy with
  | glue z w hz hw him =>
      exact leftPlacement_eq_rightPlacement_of_re_eq_one z w hz hw him
theorem squarePairMerge_respects
    {x y : SquarePair} (hxy : Relation.EqvGen SeamGenerator x y) :
    squarePairMerge x = squarePairMerge y := by
  induction hxy with
  | rel _ _ h => exact squarePairMerge_eq_of_seamGenerator h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
theorem square_re_le_one (z : square) :
    z.1.re ≤ 1 :=
  (le_abs_self z.1.re).trans (abs_re_le_maxAbs z.1 |>.trans z.2)
theorem squarePairMerge_eqvGen_inl_inr
    (z w : square)
    (hzw : squarePairMerge (.inl z) = squarePairMerge (.inr w)) :
    Relation.EqvGen SeamGenerator (.inl z) (.inr w) := by
  have hre := congrArg (fun q : square ↦ q.1.re) hzw
  have hz : z.1.re = 1 := by
    simp only [squarePairMerge, Sum.elim_inl, Sum.elim_inr,
      leftPlacement_re, rightPlacement_re] at hre
    linarith [square_re_le_one z, square_re_le_one w]
  have hw : w.1.re = 1 := by
    simp only [squarePairMerge, Sum.elim_inl, Sum.elim_inr,
      leftPlacement_re, rightPlacement_re] at hre
    linarith [square_re_le_one z, square_re_le_one w]
  have him : z.1.im = w.1.im := by
    simpa only [squarePairMerge, Sum.elim_inl, Sum.elim_inr,
      leftPlacement_im, rightPlacement_im] using
        congrArg (fun q : square ↦ q.1.im) hzw
  exact Relation.EqvGen.rel _ _
    (SeamGenerator.glue z w hz hw him)
theorem squarePairMerge_eqvGen_of_eq
    {x y : SquarePair} (hxy : squarePairMerge x = squarePairMerge y) :
    Relation.EqvGen SeamGenerator x y := by
  cases x with
  | inl z =>
      cases y with
      | inl w =>
          have hzw : z = w := leftPlacement_injective hxy
          subst w
          exact Relation.EqvGen.refl _
      | inr w =>
          exact squarePairMerge_eqvGen_inl_inr z w hxy
  | inr z =>
      cases y with
      | inl w =>
          exact Relation.EqvGen.symm _ _
            (squarePairMerge_eqvGen_inl_inr w z hxy.symm)
      | inr w =>
          have hzw : z = w := rightPlacement_injective hxy
          subst w
          exact Relation.EqvGen.refl _
noncomputable def squareGluingMap : C(SquareGluing, square) where
  toFun :=
    Quotient.lift squarePairMerge fun _ _ hxy ↦ squarePairMerge_respects hxy
  continuous_toFun :=
    continuous_squarePairMerge.quotient_lift fun _ _ hxy ↦
      squarePairMerge_respects hxy
@[simp]
theorem squareGluingMap_mk (x : SquarePair) :
    squareGluingMap (@Quotient.mk'' SquarePair seamSetoid x) =
      squarePairMerge x :=
  rfl
theorem squareGluingMap_injective :
    Function.Injective squareGluingMap := by
  intro q r hqr
  induction q using Quotient.inductionOn' with
  | _ x =>
      induction r using Quotient.inductionOn' with
      | _ y =>
          apply Quotient.sound
          apply squarePairMerge_eqvGen_of_eq
          simpa only [squareGluingMap_mk] using hqr
theorem squareGluingMap_surjective :
    Function.Surjective squareGluingMap := by
  intro z
  rcases leftPlacement_or_rightPlacement z with ⟨w, hw⟩ | ⟨w, hw⟩
  · refine ⟨@Quotient.mk'' SquarePair seamSetoid (.inl w), ?_⟩
    change leftPlacement w = z
    exact hw
  · refine ⟨@Quotient.mk'' SquarePair seamSetoid (.inr w), ?_⟩
    change rightPlacement w = z
    exact hw
theorem isCompact_square : IsCompact square :=
  isCompact_iff_isClosed_bounded.mpr ⟨isClosed_square, isBounded_square⟩
noncomputable def squareGluingHomeomorph : SquareGluing ≃ₜ square := by
  letI : CompactSpace square :=
    isCompact_iff_compactSpace.mp isCompact_square
  let e : SquareGluing ≃ square :=
    Equiv.ofBijective squareGluingMap
      ⟨squareGluingMap_injective, squareGluingMap_surjective⟩
  exact Continuous.homeoOfEquivCompactToT2
    (f := e) squareGluingMap.continuous
@[simp]
theorem squareGluingHomeomorph_apply (q : SquareGluing) :
    squareGluingHomeomorph q = squareGluingMap q :=
  rfl
abbrev ChildPair (l r : ℕ) :=
  Sum (PolygonCell (l + 1)) (PolygonCell (r + 1))
inductive ChildSeamGenerator (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    ChildPair l r → ChildPair l r → Prop
  | glue (z : PolygonCell (l + 1)) (w : PolygonCell (r + 1))
      (hz : (finalSideCellHomeomorph l hl z).1.re = 1)
      (hw : (firstSideCellHomeomorph r hr w).1.re = 1)
      (him :
        (finalSideCellHomeomorph l hl z).1.im =
          (firstSideCellHomeomorph r hr w).1.im) :
      ChildSeamGenerator l r hl hr (.inl z) (.inr w)
abbrev childSeamSetoid (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    Setoid (ChildPair l r) :=
  Relation.EqvGen.setoid (ChildSeamGenerator l r hl hr)
abbrev ChildGluing (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :=
  Quotient (childSeamSetoid l r hl hr)
noncomputable def childPairSquarePairHomeomorph
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    ChildPair l r ≃ₜ SquarePair :=
  Homeomorph.sumCongr
    (finalSideCellHomeomorph l hl)
    (firstSideCellHomeomorph r hr)
@[simp]
theorem childPairSquarePairHomeomorph_inl
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (z : PolygonCell (l + 1)) :
    childPairSquarePairHomeomorph l r hl hr (.inl z) =
      .inl (finalSideCellHomeomorph l hl z) :=
  rfl
@[simp]
theorem childPairSquarePairHomeomorph_inr
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (z : PolygonCell (r + 1)) :
    childPairSquarePairHomeomorph l r hl hr (.inr z) =
      .inr (firstSideCellHomeomorph r hr z) :=
  rfl
theorem childSeamGenerator_map
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    {x y : ChildPair l r}
    (hxy : ChildSeamGenerator l r hl hr x y) :
    SeamGenerator
      (childPairSquarePairHomeomorph l r hl hr x)
      (childPairSquarePairHomeomorph l r hl hr y) := by
  cases hxy with
  | glue z w hz hw him =>
      exact SeamGenerator.glue
        (finalSideCellHomeomorph l hl z)
        (firstSideCellHomeomorph r hr w) hz hw him
theorem childSeamGenerator_comap
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    {x y : ChildPair l r}
    (hxy :
      SeamGenerator
        (childPairSquarePairHomeomorph l r hl hr x)
        (childPairSquarePairHomeomorph l r hl hr y)) :
    ChildSeamGenerator l r hl hr x y := by
  cases x <;> cases y
  all_goals
    cases hxy
  case inl.inr.glue z w hz hw him =>
    exact ChildSeamGenerator.glue z w hz hw him
theorem childSeam_eqvGen_iff
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (x y : ChildPair l r) :
    Relation.EqvGen (ChildSeamGenerator l r hl hr) x y ↔
      Relation.EqvGen SeamGenerator
        (childPairSquarePairHomeomorph l r hl hr x)
        (childPairSquarePairHomeomorph l r hl hr y) := by
  constructor
  · intro hxy
    induction hxy with
    | rel _ _ h =>
        exact Relation.EqvGen.rel _ _
          (childSeamGenerator_map l r hl hr h)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ =>
        exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro hxy
    let e := childPairSquarePairHomeomorph l r hl hr
    have hcomap :
        ∀ {u v : SquarePair}, Relation.EqvGen SeamGenerator u v →
          Relation.EqvGen (ChildSeamGenerator l r hl hr)
            (e.symm u) (e.symm v) := by
      intro u v huv
      induction huv with
      | rel _ _ h =>
          apply Relation.EqvGen.rel _ _
          apply childSeamGenerator_comap l r hl hr
          simpa only [e, Homeomorph.apply_symm_apply] using h
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ =>
          exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    simpa only [e, Homeomorph.symm_apply_apply] using hcomap hxy
noncomputable def childGluingHomeomorph
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    ChildGluing l r hl hr ≃ₜ square :=
  (Homeomorph.Quotient.congr
      (childPairSquarePairHomeomorph l r hl hr)
      (childSeam_eqvGen_iff l r hl hr)).trans
    squareGluingHomeomorph
theorem PolygonCell.side_injective_of_two_le
    {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    Function.Injective (PolygonCell.side i) := by
  intro s t hst
  have hexp :
      Circle.exp (PolygonCell.sideAngle i s) =
        Circle.exp (PolygonCell.sideAngle i t) := by
    apply Circle.ext
    exact congrArg PolygonCell.val hst
  let a : ℝ := 2 * Real.pi * i.val / n
  let b : ℝ := 2 * Real.pi * (i.val + 1) / n
  have hnpos : 0 < (n : ℝ) := by positivity
  have hab : b - a < 2 * Real.pi := by
    have hnTwo : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnOne : (1 : ℝ) < n := lt_of_lt_of_le (by norm_num) hnTwo
    have hcalc : b - a = (2 * Real.pi) / n := by
      dsimp [a, b]
      field_simp
      ring
    rw [hcalc, div_lt_iff₀ hnpos]
    nlinarith [Real.pi_pos]
  have hsMem : PolygonCell.sideAngle i s ∈ Set.Icc a b := by
    dsimp [PolygonCell.sideAngle, a, b]
    constructor
    · apply div_le_div_of_nonneg_right _ hnpos.le
      nlinarith [s.property.1, Real.pi_pos]
    · apply div_le_div_of_nonneg_right _ hnpos.le
      nlinarith [s.property.2, Real.pi_pos]
  have htMem : PolygonCell.sideAngle i t ∈ Set.Icc a b := by
    dsimp [PolygonCell.sideAngle, a, b]
    constructor
    · apply div_le_div_of_nonneg_right _ hnpos.le
      nlinarith [t.property.1, Real.pi_pos]
    · apply div_le_div_of_nonneg_right _ hnpos.le
      nlinarith [t.property.2, Real.pi_pos]
  have hangle :=
    Circle.exp_injOn_Icc hab hsMem htMem hexp
  apply Subtype.ext
  dsimp [PolygonCell.sideAngle] at hangle
  have hfactor : 2 * Real.pi / n ≠ 0 := by positivity
  have hargs :
      (i.val : ℝ) + (s : ℝ) =
        (i.val : ℝ) + (t : ℝ) := by
    apply mul_left_cancel₀ hfactor
    calc
      (2 * Real.pi / n) * ((i.val : ℝ) + (s : ℝ)) =
          2 * Real.pi * ((i.val : ℝ) + (s : ℝ)) / n := by ring
      _ = 2 * Real.pi * ((i.val : ℝ) + (t : ℝ)) / n := hangle
      _ = (2 * Real.pi / n) * ((i.val : ℝ) + (t : ℝ)) := by ring
  exact add_left_cancel hargs
inductive ParamChildSeamGenerator (l r : ℕ) :
    ChildPair l r → ChildPair l r → Prop
  | glue (t : unitInterval) :
      ParamChildSeamGenerator l r
        (.inl (PolygonCell.side (Fin.last l) t))
        (.inr
          (PolygonCell.side (0 : Fin (r + 1))
            (unitInterval.symm t)))
theorem paramChildSeamGenerator_to_childSeam
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    {x y : ChildPair l r}
    (hxy : ParamChildSeamGenerator l r x y) :
    ChildSeamGenerator l r hl hr x y := by
  cases hxy with
  | glue t =>
      refine ChildSeamGenerator.glue _ _
        (finalSideCellHomeomorph_side_re l hl t)
        (firstSideCellHomeomorph_side_re r hr (unitInterval.symm t)) ?_
      exact congrArg Complex.im
        (finalSideCell_eq_firstSideCell_symm l r hl hr t)
theorem childSeamGenerator_to_paramEqvGen
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    {x y : ChildPair l r}
    (hxy : ChildSeamGenerator l r hl hr x y) :
    Relation.EqvGen (ParamChildSeamGenerator l r) x y := by
  cases hxy with
  | glue z w hz hw him =>
      obtain ⟨t, ht⟩ :=
        exists_finalSideCellHomeomorph_side_of_re_eq_one l hl
          (finalSideCellHomeomorph l hl z) hz
      obtain ⟨u, hu⟩ :=
        exists_firstSideCellHomeomorph_side_of_re_eq_one r hr
          (firstSideCellHomeomorph r hr w) hw
      have hzSide : z = PolygonCell.side (Fin.last l) t := by
        apply (finalSideCellHomeomorph l hl).injective
        exact ht.symm
      have hwSide :
          w = PolygonCell.side (0 : Fin (r + 1)) u := by
        apply (firstSideCellHomeomorph r hr).injective
        exact hu.symm
      have hSquare :
          finalSideCellHomeomorph l hl z =
            firstSideCellHomeomorph r hr w := by
        apply Subtype.ext
        apply Complex.ext
        · exact hz.trans hw.symm
        · exact him
      have hside :
          PolygonCell.side (0 : Fin (r + 1)) u =
            PolygonCell.side (0 : Fin (r + 1))
              (unitInterval.symm t) := by
        apply (firstSideCellHomeomorph r hr).injective
        calc
          firstSideCellHomeomorph r hr
              (PolygonCell.side (0 : Fin (r + 1)) u) =
              firstSideCellHomeomorph r hr w := congrArg _ hwSide.symm
          _ = finalSideCellHomeomorph l hl z := hSquare.symm
          _ = finalSideCellHomeomorph l hl
              (PolygonCell.side (Fin.last l) t) := congrArg _ hzSide
          _ = firstSideCellHomeomorph r hr
              (PolygonCell.side (0 : Fin (r + 1))
                (unitInterval.symm t)) := by
                apply Subtype.ext
                exact finalSideCell_eq_firstSideCell_symm l r hl hr t
      have hut : u = unitInterval.symm t :=
        PolygonCell.side_injective_of_two_le
          (n := r + 1) (by omega) (0 : Fin (r + 1)) hside
      subst u
      rw [hzSide, hwSide]
      exact Relation.EqvGen.rel _ _
        (ParamChildSeamGenerator.glue t)
theorem paramChildSeam_eqvGen_iff
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (x y : ChildPair l r) :
    Relation.EqvGen (ParamChildSeamGenerator l r) x y ↔
      Relation.EqvGen (ChildSeamGenerator l r hl hr) x y := by
  constructor
  · intro hxy
    induction hxy with
    | rel _ _ h =>
        exact Relation.EqvGen.rel _ _
          (paramChildSeamGenerator_to_childSeam l r hl hr h)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ =>
        exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro hxy
    induction hxy with
    | rel _ _ h =>
        exact childSeamGenerator_to_paramEqvGen l r hl hr h
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ =>
        exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
abbrev paramChildSeamSetoid (l r : ℕ) :
    Setoid (ChildPair l r) :=
  Relation.EqvGen.setoid (ParamChildSeamGenerator l r)
abbrev ParamChildGluing (l r : ℕ) :=
  Quotient (paramChildSeamSetoid l r)
noncomputable def paramChildGluingHomeomorph
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    ParamChildGluing l r ≃ₜ square :=
  (Homeomorph.Quotient.congrRight
      (paramChildSeam_eqvGen_iff l r hl hr)).trans
    (childGluingHomeomorph l r hl hr)
noncomputable def finalOldArcLocal
    (l : ℕ) (hl : 0 < l) : C(Set.Icc (0 : ℝ) l, square) where
  toFun s :=
    finalSideCellHomeomorph l hl
      (PolygonCell.ofCircle (l + 1)
        (Circle.exp (2 * Real.pi * s.1 / (l + 1))))
  continuous_toFun := by
    apply (finalSideCellHomeomorph l hl).continuous.comp
    apply (PolygonCell.ofCircle (l + 1)).continuous.comp
    apply Circle.exp.continuous.comp
    fun_prop
noncomputable def firstOldArcLocal
    (r : ℕ) (hr : 0 < r) : C(Set.Icc (0 : ℝ) r, square) where
  toFun s :=
    firstSideCellHomeomorph r hr
      (PolygonCell.ofCircle (r + 1)
        (Circle.exp
          (2 * Real.pi * (1 + s.1) / (r + 1))))
  continuous_toFun := by
    apply (firstSideCellHomeomorph r hr).continuous.comp
    apply (PolygonCell.ofCircle (r + 1)).continuous.comp
    apply Circle.exp.continuous.comp
    fun_prop
@[simp]
theorem finalOldArcLocal_apply
    (l : ℕ) (hl : 0 < l) (s : Set.Icc (0 : ℝ) l) :
    finalOldArcLocal l hl s =
      finalSideCellHomeomorph l hl
        (PolygonCell.ofCircle (l + 1)
          (Circle.exp (2 * Real.pi * s.1 / (l + 1)))) :=
  rfl
@[simp]
theorem firstOldArcLocal_apply
    (r : ℕ) (hr : 0 < r) (s : Set.Icc (0 : ℝ) r) :
    firstOldArcLocal r hr s =
      firstSideCellHomeomorph r hr
        (PolygonCell.ofCircle (r + 1)
          (Circle.exp
            (2 * Real.pi * (1 + s.1) / (r + 1)))) :=
  rfl
theorem finalOldArcLocal_re_eq_one_iff_endpoint
    (l : ℕ) (hl : 0 < l) (s : Set.Icc (0 : ℝ) l) :
    (finalOldArcLocal l hl s).1.re = 1 ↔
      s.1 = 0 ∨ s.1 = l := by
  constructor
  · intro hre
    obtain ⟨t, ht⟩ :=
      exists_finalSideCellHomeomorph_side_of_re_eq_one l hl
        (finalOldArcLocal l hl s) hre
    have hcell :
        PolygonCell.ofCircle (l + 1)
            (Circle.exp (2 * Real.pi * s.1 / (l + 1))) =
          PolygonCell.side (Fin.last l) t := by
      apply (finalSideCellHomeomorph l hl).injective
      exact ht.symm
    have hexp :
        Circle.exp (2 * Real.pi * s.1 / (l + 1)) =
          Circle.exp
            (2 * Real.pi * ((l : ℝ) + (t : ℝ)) / (l + 1)) := by
      apply Circle.ext
      simpa [PolygonCell.ofCircle, PolygonCell.side,
        PolygonCell.sideAngle] using congrArg PolygonCell.val hcell
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hexp
    have hnpos : 0 < (l + 1 : ℝ) := by positivity
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    have heq :
        s.1 = (l : ℝ) + (t : ℝ) + (k : ℝ) * (l + 1) := by
      field_simp [hnpos.ne'] at hk
      nlinarith [Real.pi_pos]
    have hkUpper : (k : ℝ) ≤ 0 := by
      nlinarith [s.2.2, t.property.1, hnpos]
    have hkLower : (-1 : ℝ) ≤ k := by
      nlinarith [s.2.1, t.property.2, hnpos]
    have hkUpperInt : k ≤ 0 := by exact_mod_cast hkUpper
    have hkLowerInt : (-1 : ℤ) ≤ k := by exact_mod_cast hkLower
    have hkCases : k = -1 ∨ k = 0 := by omega
    rcases hkCases with rfl | rfl
    · left
      norm_num at heq
      nlinarith [s.2.1, t.property.2]
    · right
      norm_num at heq
      exact_mod_cast (by nlinarith [s.2.2, t.property.1] :
        s.1 = (l : ℝ))
  · intro hs
    rcases hs with hs | hs
    · have hs0 : s = ⟨0, by constructor <;> positivity⟩ :=
        Subtype.ext hs
      subst s
      rw [finalOldArcLocal_apply]
      norm_num
      change
        (finalSideCellHomeomorph l hl
          (PolygonCell.ofCircle (l + 1) 1)).1.re = 1
      have hcell :
          PolygonCell.ofCircle (l + 1) 1 =
            PolygonCell.side (Fin.last l) 1 := by
        change
          PolygonCell.ofCircle (l + 1) 1 =
            PolygonCell.ofCircle (l + 1)
              (Circle.exp (PolygonCell.sideAngle (Fin.last l) 1))
        apply congrArg (PolygonCell.ofCircle (l + 1))
        rw [← Circle.exp_zero]
        apply Circle.exp_eq_exp.mpr
        refine ⟨-1, ?_⟩
        simp [PolygonCell.sideAngle]
        field_simp [hl.ne']
        ring
      rw [hcell]
      exact finalSideCellHomeomorph_side_re l hl 1
    · have hsl : s = ⟨l, by simp⟩ := Subtype.ext hs
      subst s
      rw [finalOldArcLocal_apply]
      change
        (finalSideCellHomeomorph l hl
          (PolygonCell.ofCircle (l + 1)
            (Circle.exp (2 * Real.pi * l / (l + 1))))).1.re = 1
      have hcell :
          PolygonCell.ofCircle (l + 1)
              (Circle.exp (2 * Real.pi * l / (l + 1))) =
            PolygonCell.side (Fin.last l) 0 := by
        change
          PolygonCell.ofCircle (l + 1)
              (Circle.exp (2 * Real.pi * l / (l + 1))) =
            PolygonCell.ofCircle (l + 1)
              (Circle.exp
                (PolygonCell.sideAngle (Fin.last l) 0))
        apply congrArg (PolygonCell.ofCircle (l + 1))
        apply congrArg Circle.exp
        unfold PolygonCell.sideAngle
        simp only [Fin.val_last]
        push_cast
        ring
      rw [hcell]
      exact finalSideCellHomeomorph_side_re l hl 0
theorem finalOldArcLocal_zero_im
    (l : ℕ) (hl : 0 < l) :
    (finalOldArcLocal l hl ⟨0, by constructor <;> positivity⟩).1.im = 1 := by
  rw [finalOldArcLocal_apply]
  norm_num
  have hcell :
      PolygonCell.ofCircle (l + 1) 1 =
        PolygonCell.side (Fin.last l) 1 := by
    change
      PolygonCell.ofCircle (l + 1) 1 =
        PolygonCell.ofCircle (l + 1)
          (Circle.exp (PolygonCell.sideAngle (Fin.last l) 1))
    apply congrArg (PolygonCell.ofCircle (l + 1))
    rw [← Circle.exp_zero]
    apply Circle.exp_eq_exp.mpr
    refine ⟨-1, ?_⟩
    simp [PolygonCell.sideAngle]
    field_simp [hl.ne']
    ring
  rw [hcell, finalSideCellHomeomorph_side]
  exact finalSideBoundaryHomeomorph_one_im l hl
theorem finalOldArcLocal_last_im
    (l : ℕ) (hl : 0 < l) :
    (finalOldArcLocal l hl ⟨l, by simp⟩).1.im = -1 := by
  rw [finalOldArcLocal_apply]
  change
    (finalSideCellHomeomorph l hl
      (PolygonCell.ofCircle (l + 1)
        (Circle.exp (2 * Real.pi * l / (l + 1))))).1.im = -1
  have hcell :
      PolygonCell.ofCircle (l + 1)
          (Circle.exp (2 * Real.pi * l / (l + 1))) =
        PolygonCell.side (Fin.last l) 0 := by
    change
      PolygonCell.ofCircle (l + 1)
          (Circle.exp (2 * Real.pi * l / (l + 1))) =
        PolygonCell.ofCircle (l + 1)
          (Circle.exp
            (PolygonCell.sideAngle (Fin.last l) 0))
    apply congrArg (PolygonCell.ofCircle (l + 1))
    apply congrArg Circle.exp
    unfold PolygonCell.sideAngle
    simp only [Fin.val_last]
    push_cast
    ring
  rw [hcell, finalSideCellHomeomorph_side]
  exact finalSideBoundaryHomeomorph_zero_im l hl
theorem finalOldArcLocal_abs_im_eq_one_of_re_eq_one
    (l : ℕ) (hl : 0 < l) (s : Set.Icc (0 : ℝ) l)
    (hs : (finalOldArcLocal l hl s).1.re = 1) :
    |(finalOldArcLocal l hl s).1.im| = 1 := by
  rcases (finalOldArcLocal_re_eq_one_iff_endpoint l hl s).mp hs with h | h
  · have hs0 : s = ⟨0, by constructor <;> positivity⟩ := Subtype.ext h
    subst s
    rw [finalOldArcLocal_zero_im]
    norm_num
  · have hsl : s = ⟨l, by simp⟩ := Subtype.ext h
    subst s
    rw [finalOldArcLocal_last_im]
    norm_num
theorem firstOldArcLocal_re_eq_one_iff_endpoint
    (r : ℕ) (hr : 0 < r) (s : Set.Icc (0 : ℝ) r) :
    (firstOldArcLocal r hr s).1.re = 1 ↔
      s.1 = 0 ∨ s.1 = r := by
  constructor
  · intro hre
    obtain ⟨t, ht⟩ :=
      exists_firstSideCellHomeomorph_side_of_re_eq_one r hr
        (firstOldArcLocal r hr s) hre
    have hcell :
        PolygonCell.ofCircle (r + 1)
            (Circle.exp
              (2 * Real.pi * (1 + s.1) / (r + 1))) =
          PolygonCell.side (0 : Fin (r + 1)) t := by
      apply (firstSideCellHomeomorph r hr).injective
      exact ht.symm
    have hexp :
        Circle.exp
            (2 * Real.pi * (1 + s.1) / (r + 1)) =
          Circle.exp (2 * Real.pi * (t : ℝ) / (r + 1)) := by
      apply Circle.ext
      simpa [PolygonCell.ofCircle, PolygonCell.side,
        PolygonCell.sideAngle] using congrArg PolygonCell.val hcell
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hexp
    have hnpos : 0 < (r + 1 : ℝ) := by positivity
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    have heq :
        1 + s.1 = (t : ℝ) + (k : ℝ) * (r + 1) := by
      field_simp [hnpos.ne'] at hk
      nlinarith [Real.pi_pos]
    have hkUpper : (k : ℝ) ≤ 1 := by
      nlinarith [s.2.2, t.property.1, hnpos]
    have hkLower : (0 : ℝ) ≤ k := by
      nlinarith [s.2.1, t.property.2, hnpos]
    have hkUpperInt : k ≤ 1 := by exact_mod_cast hkUpper
    have hkLowerInt : (0 : ℤ) ≤ k := by exact_mod_cast hkLower
    have hkCases : k = 0 ∨ k = 1 := by omega
    rcases hkCases with rfl | rfl
    · left
      norm_num at heq
      nlinarith [s.2.1, t.property.2]
    · right
      norm_num at heq
      exact_mod_cast (by nlinarith [s.2.2, t.property.1] :
        s.1 = (r : ℝ))
  · intro hs
    rcases hs with hs | hs
    · have hs0 : s = ⟨0, by constructor <;> positivity⟩ :=
        Subtype.ext hs
      subst s
      rw [firstOldArcLocal_apply]
      norm_num
      change
        (firstSideCellHomeomorph r hr
          (PolygonCell.ofCircle (r + 1)
            (Circle.exp (2 * Real.pi / (r + 1))))).1.re = 1
      have hcell :
          PolygonCell.ofCircle (r + 1)
              (Circle.exp (2 * Real.pi / (r + 1))) =
            PolygonCell.side (0 : Fin (r + 1)) 1 := by
        change
          PolygonCell.ofCircle (r + 1)
              (Circle.exp (2 * Real.pi / (r + 1))) =
            PolygonCell.ofCircle (r + 1)
              (Circle.exp
                (PolygonCell.sideAngle (0 : Fin (r + 1)) 1))
        apply congrArg (PolygonCell.ofCircle (r + 1))
        apply congrArg Circle.exp
        unfold PolygonCell.sideAngle
        norm_num
      rw [hcell]
      exact firstSideCellHomeomorph_side_re r hr 1
    · have hsr : s = ⟨r, by simp⟩ := Subtype.ext hs
      subst s
      rw [firstOldArcLocal_apply]
      change
        (firstSideCellHomeomorph r hr
          (PolygonCell.ofCircle (r + 1)
            (Circle.exp
              (2 * Real.pi * (1 + (r : ℝ)) / (r + 1))))).1.re = 1
      have hcell :
          PolygonCell.ofCircle (r + 1)
              (Circle.exp
                (2 * Real.pi * (1 + (r : ℝ)) / (r + 1))) =
            PolygonCell.side (0 : Fin (r + 1)) 0 := by
        apply PolygonCell.ext
        change
          (Circle.exp
              (2 * Real.pi * (1 + (r : ℝ)) / (r + 1)) : ℂ) =
            (Circle.exp (PolygonCell.sideAngle
              (0 : Fin (r + 1)) 0) : ℂ)
        apply congrArg (fun z : Circle ↦ (z : ℂ))
        apply Circle.exp_eq_exp.mpr
        refine ⟨1, ?_⟩
        simp [PolygonCell.sideAngle]
        field_simp [hr.ne']
        ring
      rw [hcell]
      exact firstSideCellHomeomorph_side_re r hr 0
theorem firstOldArcLocal_zero_im
    (r : ℕ) (hr : 0 < r) :
    (firstOldArcLocal r hr ⟨0, by constructor <;> positivity⟩).1.im = -1 := by
  rw [firstOldArcLocal_apply]
  norm_num
  have hcell :
      PolygonCell.ofCircle (r + 1)
          (Circle.exp (2 * Real.pi / (r + 1))) =
        PolygonCell.side (0 : Fin (r + 1)) 1 := by
    change
      PolygonCell.ofCircle (r + 1)
          (Circle.exp (2 * Real.pi / (r + 1))) =
        PolygonCell.ofCircle (r + 1)
          (Circle.exp
            (PolygonCell.sideAngle (0 : Fin (r + 1)) 1))
    apply congrArg (PolygonCell.ofCircle (r + 1))
    apply congrArg Circle.exp
    unfold PolygonCell.sideAngle
    norm_num
  rw [hcell, firstSideCellHomeomorph_side]
  have h :=
    finalSide_eq_firstSide_symm r r hr hr (0 : unitInterval)
  have him := congrArg (fun z : boundary ↦ z.1.im) h
  calc
    (firstSideBoundaryHomeomorph r hr
        (Circle.exp
          (PolygonCell.sideAngle (0 : Fin (r + 1)) 1))).1.im =
        (finalSideBoundaryHomeomorph r hr
          (Circle.exp
            (PolygonCell.sideAngle (Fin.last r) 0))).1.im := by
          simpa using him.symm
    _ = -1 := finalSideBoundaryHomeomorph_zero_im r hr
theorem firstOldArcLocal_last_im
    (r : ℕ) (hr : 0 < r) :
    (firstOldArcLocal r hr ⟨r, by simp⟩).1.im = 1 := by
  rw [firstOldArcLocal_apply]
  change
    (firstSideCellHomeomorph r hr
      (PolygonCell.ofCircle (r + 1)
        (Circle.exp
          (2 * Real.pi * (1 + (r : ℝ)) / (r + 1))))).1.im = 1
  have hcell :
      PolygonCell.ofCircle (r + 1)
          (Circle.exp
            (2 * Real.pi * (1 + (r : ℝ)) / (r + 1))) =
        PolygonCell.side (0 : Fin (r + 1)) 0 := by
    apply PolygonCell.ext
    change
      (Circle.exp
          (2 * Real.pi * (1 + (r : ℝ)) / (r + 1)) : ℂ) =
        (Circle.exp
          (PolygonCell.sideAngle (0 : Fin (r + 1)) 0) : ℂ)
    apply congrArg (fun z : Circle ↦ (z : ℂ))
    apply Circle.exp_eq_exp.mpr
    refine ⟨1, ?_⟩
    simp [PolygonCell.sideAngle]
    field_simp [hr.ne']
    ring
  rw [hcell, firstSideCellHomeomorph_side]
  have h :=
    finalSide_eq_firstSide_symm r r hr hr (1 : unitInterval)
  have him := congrArg (fun z : boundary ↦ z.1.im) h
  calc
    (firstSideBoundaryHomeomorph r hr
        (Circle.exp
          (PolygonCell.sideAngle (0 : Fin (r + 1)) 0))).1.im =
        (finalSideBoundaryHomeomorph r hr
          (Circle.exp
            (PolygonCell.sideAngle (Fin.last r) 1))).1.im := by
          simpa using him.symm
    _ = 1 := finalSideBoundaryHomeomorph_one_im r hr
theorem firstOldArcLocal_abs_im_eq_one_of_re_eq_one
    (r : ℕ) (hr : 0 < r) (s : Set.Icc (0 : ℝ) r)
    (hs : (firstOldArcLocal r hr s).1.re = 1) :
    |(firstOldArcLocal r hr s).1.im| = 1 := by
  rcases (firstOldArcLocal_re_eq_one_iff_endpoint r hr s).mp hs with h | h
  · have hs0 : s = ⟨0, by constructor <;> positivity⟩ := Subtype.ext h
    subst s
    rw [firstOldArcLocal_zero_im]
    norm_num
  · have hsr : s = ⟨r, by simp⟩ := Subtype.ext h
    subst s
    rw [firstOldArcLocal_last_im]
    norm_num
theorem finalOldArcLocal_mem_boundary
    (l : ℕ) (hl : 0 < l) (s : Set.Icc (0 : ℝ) l) :
    (finalOldArcLocal l hl s).1 ∈ boundary := by
  rw [finalOldArcLocal_apply]
  change
    maxAbs
      (cellSquareHomeomorph (finalSideBoundaryHomeomorph l hl)
        (PolygonCell.ofCircle (l + 1)
          (Circle.exp (2 * Real.pi * s.1 / (l + 1))))).1 = 1
  rw [cellSquareHomeomorph_ofCircle]
  exact
    (finalSideBoundaryHomeomorph l hl
      (Circle.exp (2 * Real.pi * s.1 / (l + 1)))).property
theorem firstOldArcLocal_mem_boundary
    (r : ℕ) (hr : 0 < r) (s : Set.Icc (0 : ℝ) r) :
    (firstOldArcLocal r hr s).1 ∈ boundary := by
  rw [firstOldArcLocal_apply]
  change
    maxAbs
      (cellSquareHomeomorph (firstSideBoundaryHomeomorph r hr)
        (PolygonCell.ofCircle (r + 1)
          (Circle.exp
            (2 * Real.pi * (1 + s.1) / (r + 1))))).1 = 1
  rw [cellSquareHomeomorph_ofCircle]
  exact
    (firstSideBoundaryHomeomorph r hr
      (Circle.exp
        (2 * Real.pi * (1 + s.1) / (r + 1)))).property
theorem leftPlacement_mem_boundary_of_mem_boundary
    (z : square) (hz : z.1 ∈ boundary)
    (hseam : z.1.re = 1 → |z.1.im| = 1) :
    (leftPlacement z).1 ∈ boundary := by
  change maxAbs (leftPlacement z).1 = 1
  apply le_antisymm (leftPlacement z).2
  change 1 ≤ max |(z.1.re - 1) / 2| |z.1.im|
  change max |z.1.re| |z.1.im| = 1 at hz
  rcases le_total |z.1.re| |z.1.im| with hle | hle
  · have him : |z.1.im| = 1 := by
      rw [max_eq_right hle] at hz
      exact hz
    rw [him]
    exact le_max_right _ _
  · have hreAbs : |z.1.re| = 1 := by
      rw [max_eq_left hle] at hz
      exact hz
    rcases eq_or_eq_neg_of_abs_eq (by simpa using hreAbs) with hre | hre
    · have him := hseam hre
      rw [him]
      exact le_max_right _ _
    · have hre' : z.1.re = -1 := by simpa using hre
      rw [hre']
      norm_num
theorem rightPlacement_mem_boundary_of_mem_boundary
    (z : square) (hz : z.1 ∈ boundary)
    (hseam : z.1.re = 1 → |z.1.im| = 1) :
    (rightPlacement z).1 ∈ boundary := by
  change maxAbs (rightPlacement z).1 = 1
  apply le_antisymm (rightPlacement z).2
  change 1 ≤ max |(1 - z.1.re) / 2| |z.1.im|
  change max |z.1.re| |z.1.im| = 1 at hz
  rcases le_total |z.1.re| |z.1.im| with hle | hle
  · have him : |z.1.im| = 1 := by
      rw [max_eq_right hle] at hz
      exact hz
    rw [him]
    exact le_max_right _ _
  · have hreAbs : |z.1.re| = 1 := by
      rw [max_eq_left hle] at hz
      exact hz
    rcases eq_or_eq_neg_of_abs_eq (by simpa using hreAbs) with hre | hre
    · have him := hseam hre
      rw [him]
      exact le_max_right _ _
    · have hre' : z.1.re = -1 := by simpa using hre
      rw [hre']
      norm_num
noncomputable def finalOldArc
    (l : ℕ) (hl : 0 < l) : C(Set.Icc (0 : ℝ) l, boundary) where
  toFun s :=
    ⟨(leftPlacement (finalOldArcLocal l hl s)).1,
      leftPlacement_mem_boundary_of_mem_boundary
        (finalOldArcLocal l hl s)
        (finalOldArcLocal_mem_boundary l hl s)
        (finalOldArcLocal_abs_im_eq_one_of_re_eq_one l hl s)⟩
  continuous_toFun := by
    apply continuous_induced_rng.2
    change Continuous (fun s : Set.Icc (0 : ℝ) l ↦
      (leftPlacement (finalOldArcLocal l hl s)).1)
    exact continuous_subtype_val.comp
      (leftPlacement.continuous.comp
        (finalOldArcLocal l hl).continuous)
noncomputable def firstOldArc
    (r : ℕ) (hr : 0 < r) : C(Set.Icc (0 : ℝ) r, boundary) where
  toFun s :=
    ⟨(rightPlacement (firstOldArcLocal r hr s)).1,
      rightPlacement_mem_boundary_of_mem_boundary
        (firstOldArcLocal r hr s)
        (firstOldArcLocal_mem_boundary r hr s)
        (firstOldArcLocal_abs_im_eq_one_of_re_eq_one r hr s)⟩
  continuous_toFun := by
    apply continuous_induced_rng.2
    change Continuous (fun s : Set.Icc (0 : ℝ) r ↦
      (rightPlacement (firstOldArcLocal r hr s)).1)
    exact continuous_subtype_val.comp
      (rightPlacement.continuous.comp
        (firstOldArcLocal r hr).continuous)
@[simp]
theorem finalOldArc_val
    (l : ℕ) (hl : 0 < l) (s : Set.Icc (0 : ℝ) l) :
    (finalOldArc l hl s).1 =
      (leftPlacement (finalOldArcLocal l hl s)).1 :=
  rfl
theorem firstOldArc_val
    (r : ℕ) (hr : 0 < r) (s : Set.Icc (0 : ℝ) r) :
    (firstOldArc r hr s).1 =
      (rightPlacement (firstOldArcLocal r hr s)).1 :=
  rfl
theorem finalOldArc_zero_re (l : ℕ) (hl : 0 < l) :
    (finalOldArc l hl ⟨0, by constructor <;> positivity⟩).1.re = 0 := by
  rw [finalOldArc_val, leftPlacement_re]
  rw [(finalOldArcLocal_re_eq_one_iff_endpoint l hl _).2 (Or.inl rfl)]
  norm_num
theorem finalOldArc_zero_im (l : ℕ) (hl : 0 < l) :
    (finalOldArc l hl ⟨0, by constructor <;> positivity⟩).1.im = 1 := by
  exact finalOldArcLocal_zero_im l hl
theorem finalOldArc_last_re (l : ℕ) (hl : 0 < l) :
    (finalOldArc l hl ⟨l, by simp⟩).1.re = 0 := by
  rw [finalOldArc_val, leftPlacement_re]
  rw [(finalOldArcLocal_re_eq_one_iff_endpoint l hl _).2 (Or.inr rfl)]
  norm_num
theorem finalOldArc_last_im (l : ℕ) (hl : 0 < l) :
    (finalOldArc l hl ⟨l, by simp⟩).1.im = -1 := by
  exact finalOldArcLocal_last_im l hl
theorem firstOldArc_zero_re (r : ℕ) (hr : 0 < r) :
    (firstOldArc r hr ⟨0, by constructor <;> positivity⟩).1.re = 0 := by
  rw [firstOldArc_val, rightPlacement_re]
  rw [(firstOldArcLocal_re_eq_one_iff_endpoint r hr _).2 (Or.inl rfl)]
  norm_num
theorem firstOldArc_zero_im (r : ℕ) (hr : 0 < r) :
    (firstOldArc r hr ⟨0, by constructor <;> positivity⟩).1.im = -1 := by
  exact firstOldArcLocal_zero_im r hr
theorem firstOldArc_last_re (r : ℕ) (hr : 0 < r) :
    (firstOldArc r hr ⟨r, by simp⟩).1.re = 0 := by
  rw [firstOldArc_val, rightPlacement_re]
  rw [(firstOldArcLocal_re_eq_one_iff_endpoint r hr _).2 (Or.inr rfl)]
  norm_num
@[simp]
theorem firstOldArc_last_im (r : ℕ) (hr : 0 < r) :
    (firstOldArc r hr ⟨r, by simp⟩).1.im = 1 := by
  exact firstOldArcLocal_last_im r hr
theorem finalOldArc_re_nonpos
    (l : ℕ) (hl : 0 < l) (s : Set.Icc (0 : ℝ) l) :
    (finalOldArc l hl s).1.re ≤ 0 :=
  leftPlacement_re_nonpos (finalOldArcLocal l hl s)
theorem firstOldArc_re_nonneg
    (r : ℕ) (hr : 0 < r) (s : Set.Icc (0 : ℝ) r) :
    0 ≤ (firstOldArc r hr s).1.re :=
  rightPlacement_re_nonneg (firstOldArcLocal r hr s)
theorem finalOldArc_re_eq_zero_iff_endpoint
    (l : ℕ) (hl : 0 < l) (s : Set.Icc (0 : ℝ) l) :
    (finalOldArc l hl s).1.re = 0 ↔
      s.1 = 0 ∨ s.1 = l := by
  rw [finalOldArc_val, leftPlacement_re]
  constructor
  · intro h
    apply (finalOldArcLocal_re_eq_one_iff_endpoint l hl s).mp
    linarith
  · intro h
    rw [(finalOldArcLocal_re_eq_one_iff_endpoint l hl s).2 h]
    norm_num
theorem firstOldArc_re_eq_zero_iff_endpoint
    (r : ℕ) (hr : 0 < r) (s : Set.Icc (0 : ℝ) r) :
    (firstOldArc r hr s).1.re = 0 ↔
      s.1 = 0 ∨ s.1 = r := by
  rw [firstOldArc_val, rightPlacement_re]
  constructor
  · intro h
    apply (firstOldArcLocal_re_eq_one_iff_endpoint r hr s).mp
    linarith
  · intro h
    rw [(firstOldArcLocal_re_eq_one_iff_endpoint r hr s).2 h]
    norm_num
theorem finalOldArc_injective
    (l : ℕ) (hl : 0 < l) :
    Function.Injective (finalOldArc l hl) := by
  intro s t hst
  have hplacement :
      leftPlacement (finalOldArcLocal l hl s) =
        leftPlacement (finalOldArcLocal l hl t) := by
    apply Subtype.ext
    exact congrArg (fun q : boundary ↦ q.1) hst
  have hlocal :
      finalOldArcLocal l hl s = finalOldArcLocal l hl t :=
    leftPlacement_injective hplacement
  have hcell :
      PolygonCell.ofCircle (l + 1)
          (Circle.exp (2 * Real.pi * s.1 / (l + 1))) =
        PolygonCell.ofCircle (l + 1)
          (Circle.exp (2 * Real.pi * t.1 / (l + 1))) := by
    apply (finalSideCellHomeomorph l hl).injective
    simpa only [finalOldArcLocal_apply] using hlocal
  have hexp :
      Circle.exp (2 * Real.pi * s.1 / (l + 1)) =
        Circle.exp (2 * Real.pi * t.1 / (l + 1)) := by
    apply Circle.ext
    exact congrArg PolygonCell.val hcell
  let b : ℝ := 2 * Real.pi * l / (l + 1)
  have hb : b < 2 * Real.pi := by
    dsimp [b]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < l + 1)]
    nlinarith [Real.pi_pos]
  have hsMem :
      2 * Real.pi * s.1 / (l + 1) ∈ Set.Icc (0 : ℝ) b := by
    dsimp [b]
    constructor
    · exact div_nonneg
        (mul_nonneg (mul_nonneg (by positivity) Real.pi_pos.le) s.2.1)
        (by positivity)
    · apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [s.2.2, Real.pi_pos]
  have htMem :
      2 * Real.pi * t.1 / (l + 1) ∈ Set.Icc (0 : ℝ) b := by
    dsimp [b]
    constructor
    · exact div_nonneg
        (mul_nonneg (mul_nonneg (by positivity) Real.pi_pos.le) t.2.1)
        (by positivity)
    · apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [t.2.2, Real.pi_pos]
  have hangle :=
    Circle.exp_injOn_Icc (a := 0) (b := b) (by simpa using hb)
      hsMem htMem hexp
  apply Subtype.ext
  have hfactor : 0 < 2 * Real.pi / (l + 1 : ℝ) := by positivity
  have hsform :
      2 * Real.pi * s.1 / (l + 1) =
        (2 * Real.pi / (l + 1)) * s.1 := by ring
  have htform :
      2 * Real.pi * t.1 / (l + 1) =
        (2 * Real.pi / (l + 1)) * t.1 := by ring
  rw [hsform, htform] at hangle
  exact (mul_left_cancel₀ hfactor.ne' hangle)
theorem firstOldArc_injective
    (r : ℕ) (hr : 0 < r) :
    Function.Injective (firstOldArc r hr) := by
  intro s t hst
  have hplacement :
      rightPlacement (firstOldArcLocal r hr s) =
        rightPlacement (firstOldArcLocal r hr t) := by
    apply Subtype.ext
    exact congrArg (fun q : boundary ↦ q.1) hst
  have hlocal :
      firstOldArcLocal r hr s = firstOldArcLocal r hr t :=
    rightPlacement_injective hplacement
  have hcell :
      PolygonCell.ofCircle (r + 1)
          (Circle.exp
            (2 * Real.pi * (1 + s.1) / (r + 1))) =
        PolygonCell.ofCircle (r + 1)
          (Circle.exp
            (2 * Real.pi * (1 + t.1) / (r + 1))) := by
    apply (firstSideCellHomeomorph r hr).injective
    simpa only [firstOldArcLocal_apply] using hlocal
  have hexp :
      Circle.exp
          (2 * Real.pi * (1 + s.1) / (r + 1)) =
        Circle.exp
          (2 * Real.pi * (1 + t.1) / (r + 1)) := by
    apply Circle.ext
    exact congrArg PolygonCell.val hcell
  let a : ℝ := 2 * Real.pi / (r + 1)
  have hab : 2 * Real.pi - a < 2 * Real.pi := by
    dsimp [a]
    have : 0 < 2 * Real.pi / (r + 1 : ℝ) := by positivity
    linarith
  have hsMem :
      2 * Real.pi * (1 + s.1) / (r + 1) ∈
        Set.Icc a (2 * Real.pi) := by
    dsimp [a]
    constructor
    · apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [s.2.1, Real.pi_pos]
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < r + 1)]
      nlinarith [s.2.2, Real.pi_pos]
  have htMem :
      2 * Real.pi * (1 + t.1) / (r + 1) ∈
        Set.Icc a (2 * Real.pi) := by
    dsimp [a]
    constructor
    · apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [t.2.1, Real.pi_pos]
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < r + 1)]
      nlinarith [t.2.2, Real.pi_pos]
  have hangle :=
    Circle.exp_injOn_Icc (a := a) (b := 2 * Real.pi) hab
      hsMem htMem hexp
  apply Subtype.ext
  have hfactor : 0 < 2 * Real.pi / (r + 1 : ℝ) := by positivity
  have hsform :
      2 * Real.pi * (1 + s.1) / (r + 1) =
        (2 * Real.pi / (r + 1)) * (1 + s.1) := by ring
  have htform :
      2 * Real.pi * (1 + t.1) / (r + 1) =
        (2 * Real.pi / (r + 1)) * (1 + t.1) := by ring
  rw [hsform, htform] at hangle
  have hsum :
      (1 : ℝ) + s.1 = 1 + t.1 :=
    mul_left_cancel₀ hfactor.ne' hangle
  linarith
noncomputable def leftPerimeter (z : boundary) : ℝ :=
  -z.1.re + (1 - z.1.im) / 2 + (1 - z.1.im) * (1 + z.1.re)
theorem continuous_leftPerimeter : Continuous leftPerimeter := by
  unfold leftPerimeter
  fun_prop
theorem boundary_left_cases (z : boundary) (hz : z.1.re ≤ 0) :
    z.1.re = -1 ∨ z.1.im = 1 ∨ z.1.im = -1 := by
  have hzBoundary := z.property
  change max |z.1.re| |z.1.im| = 1 at hzBoundary
  rcases (max_eq_iff.mp hzBoundary) with hre | him
  · rcases eq_or_eq_neg_of_abs_eq hre.1 with hrePos | hreNeg
    · exfalso
      linarith
    · exact Or.inl hreNeg
  · rcases eq_or_eq_neg_of_abs_eq him.1 with himPos | himNeg
    · exact Or.inr (Or.inl himPos)
    · exact Or.inr (Or.inr himNeg)
theorem boundary_right_cases (z : boundary) (hz : 0 ≤ z.1.re) :
    z.1.re = 1 ∨ z.1.im = 1 ∨ z.1.im = -1 := by
  have hzBoundary := z.property
  change max |z.1.re| |z.1.im| = 1 at hzBoundary
  rcases (max_eq_iff.mp hzBoundary) with hre | him
  · rcases eq_or_eq_neg_of_abs_eq hre.1 with hrePos | hreNeg
    · exact Or.inl hrePos
    · exfalso
      linarith
  · rcases eq_or_eq_neg_of_abs_eq him.1 with himPos | himNeg
    · exact Or.inr (Or.inl himPos)
    · exact Or.inr (Or.inr himNeg)
theorem leftPerimeter_mem_Icc
    (z : boundary) (hz : z.1.re ≤ 0) :
    leftPerimeter z ∈ Set.Icc (0 : ℝ) 3 := by
  have hre := abs_re_le_maxAbs z.1
  have him := abs_im_le_maxAbs z.1
  rw [z.property] at hre him
  rw [abs_le] at hre him
  rcases boundary_left_cases z hz with hzLeft | hzTop | hzBottom
  · simp only [leftPerimeter, hzLeft]
    constructor <;> linarith
  · simp only [leftPerimeter, hzTop]
    constructor <;> linarith
  · simp only [leftPerimeter, hzBottom]
    constructor <;> linarith
theorem leftPerimeter_injective
    {z w : boundary} (hz : z.1.re ≤ 0) (hw : w.1.re ≤ 0)
    (hzw : leftPerimeter z = leftPerimeter w) :
    z = w := by
  have hzRe := abs_re_le_maxAbs z.1
  have hzIm := abs_im_le_maxAbs z.1
  have hwRe := abs_re_le_maxAbs w.1
  have hwIm := abs_im_le_maxAbs w.1
  rw [z.property] at hzRe hzIm
  rw [w.property] at hwRe hwIm
  rw [abs_le] at hzRe hzIm hwRe hwIm
  rcases boundary_left_cases z hz with hzLeft | hzTop | hzBottom
  · rcases boundary_left_cases w hw with hwLeft | hwTop | hwBottom
    · apply Subtype.ext
      apply Complex.ext
      · linarith
      · simp only [leftPerimeter, hzLeft, hwLeft] at hzw
        linarith
    · simp only [leftPerimeter, hzLeft, hwTop] at hzw
      apply Subtype.ext
      apply Complex.ext
      · linarith
      · linarith
    · simp only [leftPerimeter, hzLeft, hwBottom] at hzw
      apply Subtype.ext
      apply Complex.ext
      · linarith
      · linarith
  · rcases boundary_left_cases w hw with hwLeft | hwTop | hwBottom
    · simp only [leftPerimeter, hzTop, hwLeft] at hzw
      apply Subtype.ext
      apply Complex.ext
      · linarith
      · linarith
    · apply Subtype.ext
      apply Complex.ext
      · simp only [leftPerimeter, hzTop, hwTop] at hzw
        linarith
      · linarith
    · exfalso
      simp only [leftPerimeter, hzTop, hwBottom] at hzw
      linarith
  · rcases boundary_left_cases w hw with hwLeft | hwTop | hwBottom
    · simp only [leftPerimeter, hzBottom, hwLeft] at hzw
      apply Subtype.ext
      apply Complex.ext
      · linarith
      · linarith
    · exfalso
      simp only [leftPerimeter, hzBottom, hwTop] at hzw
      linarith
    · apply Subtype.ext
      apply Complex.ext
      · simp only [leftPerimeter, hzBottom, hwBottom] at hzw
        linarith
      · linarith
noncomputable def rightPerimeter (z : boundary) : ℝ :=
  leftPerimeter
    ⟨-z.1, by
      change maxAbs (-z.1) = 1
      have hzBoundary := z.property
      change maxAbs z.1 = 1 at hzBoundary
      simpa only [maxAbs, Complex.neg_re, Complex.neg_im, abs_neg] using
        hzBoundary⟩
theorem continuous_rightPerimeter : Continuous rightPerimeter := by
  unfold rightPerimeter
  exact continuous_leftPerimeter.comp
    (continuous_induced_rng.2 continuous_subtype_val.neg)
theorem rightPerimeter_mem_Icc
    (z : boundary) (hz : 0 ≤ z.1.re) :
    rightPerimeter z ∈ Set.Icc (0 : ℝ) 3 := by
  apply leftPerimeter_mem_Icc
  change -z.1.re ≤ 0
  linarith
theorem rightPerimeter_injective
    {z w : boundary} (hz : 0 ≤ z.1.re) (hw : 0 ≤ w.1.re)
    (hzw : rightPerimeter z = rightPerimeter w) :
    z = w := by
  have hneg :
      (⟨-z.1, by
          change maxAbs (-z.1) = 1
          have hzBoundary := z.property
          change maxAbs z.1 = 1 at hzBoundary
          simpa only [maxAbs, Complex.neg_re, Complex.neg_im, abs_neg] using
            hzBoundary⟩ : boundary) =
        ⟨-w.1, by
          change maxAbs (-w.1) = 1
          have hwBoundary := w.property
          change maxAbs w.1 = 1 at hwBoundary
          simpa only [maxAbs, Complex.neg_re, Complex.neg_im, abs_neg] using
            hwBoundary⟩ := by
    apply leftPerimeter_injective
    · change -z.1.re ≤ 0
      linarith
    · change -w.1.re ≤ 0
      linarith
    · exact hzw
  apply Subtype.ext
  have := congrArg (fun q : boundary ↦ q.1) hneg
  dsimp at this
  exact neg_injective this
@[simp]
theorem leftPerimeter_finalOldArc_zero (l : ℕ) (hl : 0 < l) :
    leftPerimeter
        (finalOldArc l hl ⟨0, by constructor <;> positivity⟩) =
      0 := by
  unfold leftPerimeter
  rw [finalOldArc_zero_re, finalOldArc_zero_im]
  norm_num
@[simp]
theorem leftPerimeter_finalOldArc_last (l : ℕ) (hl : 0 < l) :
    leftPerimeter (finalOldArc l hl ⟨l, by simp⟩) = 3 := by
  unfold leftPerimeter
  rw [finalOldArc_last_re, finalOldArc_last_im]
  norm_num
@[simp]
theorem rightPerimeter_firstOldArc_zero (r : ℕ) (hr : 0 < r) :
    rightPerimeter
        (firstOldArc r hr ⟨0, by constructor <;> positivity⟩) =
      0 := by
  unfold rightPerimeter leftPerimeter
  simp only [Complex.neg_re, Complex.neg_im]
  rw [firstOldArc_zero_re, firstOldArc_zero_im]
  norm_num
@[simp]
theorem rightPerimeter_firstOldArc_last (r : ℕ) (hr : 0 < r) :
    rightPerimeter (firstOldArc r hr ⟨r, by simp⟩) = 3 := by
  unfold rightPerimeter leftPerimeter
  simp only [Complex.neg_re, Complex.neg_im]
  rw [firstOldArc_last_re, firstOldArc_last_im]
  norm_num
theorem exists_finalOldArc_of_re_nonpos
    (l : ℕ) (hl : 0 < l) (z : boundary) (hz : z.1.re ≤ 0) :
    ∃ s : Set.Icc (0 : ℝ) l, finalOldArc l hl s = z := by
  letI : PreconnectedSpace (Set.Icc (0 : ℝ) l) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let perimeter : Set.Icc (0 : ℝ) l → ℝ :=
    fun s ↦ leftPerimeter (finalOldArc l hl s)
  have hcontinuous : Continuous perimeter :=
    continuous_leftPerimeter.comp (finalOldArc l hl).continuous
  have hzRange : leftPerimeter z ∈ Set.range perimeter := by
    apply (intermediate_value_univ
      (⟨0, by constructor <;> positivity⟩ : Set.Icc (0 : ℝ) l)
      ⟨l, by simp⟩ hcontinuous)
    simpa only [perimeter, leftPerimeter_finalOldArc_zero,
      leftPerimeter_finalOldArc_last] using leftPerimeter_mem_Icc z hz
  rcases hzRange with ⟨s, hs⟩
  refine ⟨s, ?_⟩
  apply leftPerimeter_injective (finalOldArc_re_nonpos l hl s) hz
  exact hs
theorem exists_firstOldArc_of_re_nonneg
    (r : ℕ) (hr : 0 < r) (z : boundary) (hz : 0 ≤ z.1.re) :
    ∃ s : Set.Icc (0 : ℝ) r, firstOldArc r hr s = z := by
  letI : PreconnectedSpace (Set.Icc (0 : ℝ) r) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let perimeter : Set.Icc (0 : ℝ) r → ℝ :=
    fun s ↦ rightPerimeter (firstOldArc r hr s)
  have hcontinuous : Continuous perimeter :=
    continuous_rightPerimeter.comp (firstOldArc r hr).continuous
  have hzRange : rightPerimeter z ∈ Set.range perimeter := by
    apply (intermediate_value_univ
      (⟨0, by constructor <;> positivity⟩ : Set.Icc (0 : ℝ) r)
      ⟨r, by simp⟩ hcontinuous)
    simpa only [perimeter, rightPerimeter_firstOldArc_zero,
      rightPerimeter_firstOldArc_last] using rightPerimeter_mem_Icc z hz
  rcases hzRange with ⟨s, hs⟩
  refine ⟨s, ?_⟩
  apply rightPerimeter_injective (firstOldArc_re_nonneg r hr s) hz
  exact hs
def finalArcParameter (l r : ℕ) :
    Set.Icc (0 : ℝ) (l + r) → Set.Icc (0 : ℝ) l :=
  fun x ↦
    ⟨min x.1 l,
      ⟨le_min x.2.1 (Nat.cast_nonneg l), min_le_right _ _⟩⟩
theorem continuous_finalArcParameter (l r : ℕ) :
    Continuous (finalArcParameter l r) := by
  apply continuous_induced_rng.2
  exact continuous_subtype_val.min continuous_const
def firstArcParameter (l r : ℕ) :
    Set.Icc (0 : ℝ) (l + r) → Set.Icc (0 : ℝ) r :=
  fun x ↦
    ⟨max (x.1 - l) 0,
      ⟨le_max_right _ _,
        max_le
          (by
            have hx := x.2.2
            linarith)
          (Nat.cast_nonneg r)⟩⟩
theorem continuous_firstArcParameter (l r : ℕ) :
    Continuous (firstArcParameter l r) := by
  apply continuous_induced_rng.2
  exact
    (continuous_subtype_val.sub continuous_const).max continuous_const
theorem finalOldArc_last_eq_firstOldArc_zero
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    finalOldArc l hl ⟨l, by simp⟩ =
      firstOldArc r hr ⟨0, by constructor <;> positivity⟩ := by
  apply Subtype.ext
  apply Complex.ext
  · exact (finalOldArc_last_re l hl).trans
      (firstOldArc_zero_re r hr).symm
  · exact (finalOldArc_last_im l hl).trans
      (firstOldArc_zero_im r hr).symm
noncomputable def outerArc
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    C(Set.Icc (0 : ℝ) (l + r), boundary) where
  toFun x :=
    if x.1 ≤ l then
      finalOldArc l hl (finalArcParameter l r x)
    else
      firstOldArc r hr (firstArcParameter l r x)
  continuous_toFun := by
    apply Continuous.if_le
      ((finalOldArc l hl).continuous.comp
        (continuous_finalArcParameter l r))
      ((firstOldArc r hr).continuous.comp
        (continuous_firstArcParameter l r))
      continuous_subtype_val continuous_const
    intro x hx
    have hxValue : x.1 = l := hx
    have hfinal :
        finalArcParameter l r x =
          (⟨l, by simp⟩ : Set.Icc (0 : ℝ) l) := by
      apply Subtype.ext
      simp [finalArcParameter, hxValue]
    have hfirst :
        firstArcParameter l r x =
          (⟨0, by constructor <;> positivity⟩ :
            Set.Icc (0 : ℝ) r) := by
      apply Subtype.ext
      simp [firstArcParameter, hxValue]
    simpa only [Function.comp_apply, hfinal, hfirst] using
      finalOldArc_last_eq_firstOldArc_zero l r hl hr
theorem outerArc_apply_of_le
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (x : Set.Icc (0 : ℝ) (l + r)) (hx : x.1 ≤ l) :
    outerArc l r hl hr x =
      finalOldArc l hl
        ⟨x.1, ⟨x.2.1, hx⟩⟩ := by
  change
    (if x.1 ≤ l then
      finalOldArc l hl (finalArcParameter l r x)
    else
      firstOldArc r hr (firstArcParameter l r x)) = _
  rw [if_pos hx]
  apply congrArg (finalOldArc l hl)
  apply Subtype.ext
  simp [finalArcParameter, min_eq_left hx]
theorem outerArc_apply_of_not_le
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (x : Set.Icc (0 : ℝ) (l + r)) (hx : ¬x.1 ≤ l) :
    outerArc l r hl hr x =
      firstOldArc r hr
        ⟨x.1 - l,
          ⟨by linarith,
            by
              have hxUpper := x.2.2
              linarith⟩⟩ := by
  change
    (if x.1 ≤ l then
      finalOldArc l hl (finalArcParameter l r x)
    else
      firstOldArc r hr (firstArcParameter l r x)) = _
  rw [if_neg hx]
  apply congrArg (firstOldArc r hr)
  apply Subtype.ext
  simp [firstArcParameter, max_eq_left (by linarith : 0 ≤ x.1 - l)]
@[simp]
theorem outerArc_zero
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    outerArc l r hl hr
        ⟨0, by constructor <;> positivity⟩ =
      finalOldArc l hl
        ⟨0, by constructor <;> positivity⟩ := by
  apply outerArc_apply_of_le
  positivity
@[simp]
theorem outerArc_split
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    outerArc l r hl hr
        ⟨l, by
          constructor
          · exact Nat.cast_nonneg l
          · have _hrNonneg : (0 : ℝ) ≤ r := Nat.cast_nonneg r
            linarith⟩ =
      finalOldArc l hl ⟨l, by simp⟩ := by
  apply outerArc_apply_of_le
  rfl
@[simp]
theorem outerArc_last
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    outerArc l r hl hr
        ⟨l + r, by
          constructor
          · positivity
          · rfl⟩ =
      firstOldArc r hr ⟨r, by simp⟩ := by
  rw [outerArc_apply_of_not_le]
  · congr 1
    apply Subtype.ext
    push_cast
    ring
  · have hrReal : (0 : ℝ) < r := by exact_mod_cast hr
    push_cast
    linarith
theorem outerArc_endpoints
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    outerArc l r hl hr
        ⟨0, by constructor <;> positivity⟩ =
      outerArc l r hl hr
        ⟨l + r, by
          constructor
          · exact add_nonneg (Nat.cast_nonneg l) (Nat.cast_nonneg r)
          · rfl⟩ := by
  rw [outerArc_zero, outerArc_last]
  apply Subtype.ext
  apply Complex.ext
  · exact (finalOldArc_zero_re l hl).trans
      (firstOldArc_last_re r hr).symm
  · exact (finalOldArc_zero_im l hl).trans
      (firstOldArc_last_im r hr).symm
theorem outerArc_surjective
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    Function.Surjective (outerArc l r hl hr) := by
  intro z
  rcases le_total z.1.re 0 with hzLeft | hzRight
  · obtain ⟨s, hs⟩ := exists_finalOldArc_of_re_nonpos l hl z hzLeft
    let x : Set.Icc (0 : ℝ) (l + r) :=
      ⟨s.1, ⟨s.2.1, s.2.2.trans (by
        have _hrNonneg : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        linarith)⟩⟩
    refine ⟨x, ?_⟩
    rw [outerArc_apply_of_le l r hl hr x s.2.2]
    simpa only [x] using hs
  · obtain ⟨s, hs⟩ := exists_firstOldArc_of_re_nonneg r hr z hzRight
    let x : Set.Icc (0 : ℝ) (l + r) :=
      ⟨l + s.1, by
        constructor
        · exact add_nonneg (Nat.cast_nonneg l) s.2.1
        · linarith [s.2.2]⟩
    refine ⟨x, ?_⟩
    by_cases hsZero : s.1 = 0
    · have hxValue : x.1 = l := by
        dsimp [x]
        linarith
      have hx :
          x = (⟨l, by
            constructor
            · exact Nat.cast_nonneg l
            · have _hrNonneg : (0 : ℝ) ≤ r := Nat.cast_nonneg r
              linarith⟩ :
            Set.Icc (0 : ℝ) (l + r)) :=
        Subtype.ext hxValue
      have hsSubtype :
          s = (⟨0, by constructor <;> positivity⟩ :
            Set.Icc (0 : ℝ) r) :=
        Subtype.ext hsZero
      rw [hx, outerArc_split,
        finalOldArc_last_eq_firstOldArc_zero l r hl hr]
      rw [← hsSubtype]
      exact hs
    · have hxNot : ¬x.1 ≤ l := by
        dsimp [x]
        have hsPos : 0 < s.1 := lt_of_le_of_ne s.2.1 (Ne.symm hsZero)
        linarith
      rw [outerArc_apply_of_not_le l r hl hr x hxNot]
      simpa only [x, add_sub_cancel_left] using hs
theorem outerArc_cross_endpoints
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (x y : Set.Icc (0 : ℝ) (l + r))
    (hx : x.1 ≤ l) (hy : ¬y.1 ≤ l)
    (hxy : outerArc l r hl hr x = outerArc l r hl hr y) :
    x.1 = 0 ∧ y.1 = l + r := by
  let sx : Set.Icc (0 : ℝ) l :=
    ⟨x.1, ⟨x.2.1, hx⟩⟩
  let ty : Set.Icc (0 : ℝ) r :=
    ⟨y.1 - l,
      ⟨by linarith,
        by
          have hyUpper := y.2.2
          linarith⟩⟩
  have harc :
      finalOldArc l hl sx = firstOldArc r hr ty := by
    rw [outerArc_apply_of_le l r hl hr x hx,
      outerArc_apply_of_not_le l r hl hr y hy] at hxy
    simpa only [sx, ty] using hxy
  have hre :=
    congrArg (fun q : boundary ↦ q.1.re) harc
  have hsNonpos := finalOldArc_re_nonpos l hl sx
  have htNonneg := firstOldArc_re_nonneg r hr ty
  have hsZero : (finalOldArc l hl sx).1.re = 0 := by
    apply le_antisymm hsNonpos
    linarith
  have htZero : (firstOldArc r hr ty).1.re = 0 := by
    apply le_antisymm
    · linarith
    · exact htNonneg
  have hsEndpoint :=
    (finalOldArc_re_eq_zero_iff_endpoint l hl sx).mp hsZero
  have htEndpoint :=
    (firstOldArc_re_eq_zero_iff_endpoint r hr ty).mp htZero
  have htNotZero : ty.1 ≠ 0 := by
    intro ht
    apply hy
    dsimp [ty] at ht
    linarith
  have htLast : ty.1 = r :=
    htEndpoint.resolve_left htNotZero
  have hsNotLast : sx.1 ≠ l := by
    intro hsLast
    have hsEq :
        sx = (⟨l, by simp⟩ : Set.Icc (0 : ℝ) l) :=
      Subtype.ext hsLast
    have htEq :
        ty = (⟨r, by simp⟩ : Set.Icc (0 : ℝ) r) :=
      Subtype.ext htLast
    have him := congrArg (fun q : boundary ↦ q.1.im) harc
    rw [hsEq, htEq, finalOldArc_last_im, firstOldArc_last_im] at him
    norm_num at him
  have hsFirst : sx.1 = 0 :=
    hsEndpoint.resolve_right hsNotLast
  constructor
  · exact hsFirst
  · dsimp [ty] at htLast
    linarith
theorem outerArc_eq_imp_endpointIdent
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (x y : Set.Icc (0 : ℝ) (l + r))
    (hxy : outerArc l r hl hr x = outerArc l r hl hr y) :
    x = y ∨
      (x.1 = 0 ∧ y.1 = l + r) ∨
      (x.1 = l + r ∧ y.1 = 0) := by
  by_cases hx : x.1 ≤ l
  · by_cases hy : y.1 ≤ l
    · left
      have hxy' := hxy
      rw [outerArc_apply_of_le l r hl hr x hx,
        outerArc_apply_of_le l r hl hr y hy] at hxy'
      have hparameters := finalOldArc_injective l hl hxy'
      apply Subtype.ext
      exact congrArg (fun q : Set.Icc (0 : ℝ) l ↦ q.1) hparameters
    · exact Or.inr (Or.inl
        (outerArc_cross_endpoints l r hl hr x y hx hy hxy))
  · by_cases hy : y.1 ≤ l
    · have hcross :=
        outerArc_cross_endpoints l r hl hr y x hy hx hxy.symm
      exact Or.inr (Or.inr ⟨hcross.2, hcross.1⟩)
    · left
      have hxy' := hxy
      rw [outerArc_apply_of_not_le l r hl hr x hx,
        outerArc_apply_of_not_le l r hl hr y hy] at hxy'
      have hparameters := firstOldArc_injective r hr hxy'
      have hvalues :=
        congrArg (fun q : Set.Icc (0 : ℝ) r ↦ q.1) hparameters
      apply Subtype.ext
      push_cast at hvalues ⊢
      linarith
section OuterBoundary
variable (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
variable [Fact (0 < (l + r : ℝ))]
def outerEndpointParameter :
    C(Set.Icc (0 : ℝ) (0 + (l + r)),
      Set.Icc (0 : ℝ) (l + r)) where
  toFun x :=
    ⟨x.1, by simpa only [zero_add] using x.2⟩
  continuous_toFun :=
    continuous_induced_rng.2 continuous_subtype_val
noncomputable def outerEndpointArc :
    C(Set.Icc (0 : ℝ) (0 + (l + r)), boundary) :=
  (outerArc l r hl hr).comp (outerEndpointParameter l r)
omit [Fact (0 < (l + r : ℝ))] in
@[simp]
theorem outerEndpointArc_apply
    (x : Set.Icc (0 : ℝ) (0 + (l + r))) :
    outerEndpointArc l r hl hr x =
      outerArc l r hl hr
        ⟨x.1, by simpa only [zero_add] using x.2⟩ :=
  rfl
theorem outerArc_endpointIdent
    (x y : Set.Icc (0 : ℝ) (0 + (l + r)))
    (hxy : AddCircle.EndpointIdent (l + r : ℝ) 0 x y) :
    outerEndpointArc l r hl hr x = outerEndpointArc l r hl hr y := by
  cases hxy
  rw [outerEndpointArc_apply, outerEndpointArc_apply]
  simpa only [zero_add] using outerArc_endpoints l r hl hr
noncomputable def outerBoundaryQuotMap :
    C(Quot (AddCircle.EndpointIdent (l + r : ℝ) 0), boundary) where
  toFun :=
    Quot.lift (outerEndpointArc l r hl hr)
      (outerArc_endpointIdent l r hl hr)
  continuous_toFun :=
    continuous_quot_lift (outerArc_endpointIdent l r hl hr)
      (outerEndpointArc l r hl hr).continuous
theorem outerBoundaryQuotMap_mk
    (x : Set.Icc (0 : ℝ) (0 + (l + r))) :
    outerBoundaryQuotMap l r hl hr (Quot.mk _ x) =
      outerEndpointArc l r hl hr x :=
  rfl
theorem outerBoundaryQuotMap_surjective :
    Function.Surjective (outerBoundaryQuotMap l r hl hr) := by
  intro z
  obtain ⟨x, hx⟩ := outerArc_surjective l r hl hr z
  let x' : Set.Icc (0 : ℝ) (0 + (l + r)) :=
    ⟨x.1, by simpa only [zero_add] using x.2⟩
  refine ⟨Quot.mk _ x', ?_⟩
  exact hx
theorem outerBoundaryQuotMap_injective :
    Function.Injective (outerBoundaryQuotMap l r hl hr) := by
  intro q₁ q₂ hq
  induction q₁ using Quot.inductionOn with
  | _ x =>
      induction q₂ using Quot.inductionOn with
      | _ y =>
          change
            outerEndpointArc l r hl hr x =
              outerEndpointArc l r hl hr y at hq
          let x' : Set.Icc (0 : ℝ) (l + r) :=
            ⟨x.1, by simpa only [zero_add] using x.2⟩
          let y' : Set.Icc (0 : ℝ) (l + r) :=
            ⟨y.1, by simpa only [zero_add] using y.2⟩
          have hq' :
              outerArc l r hl hr x' =
                outerArc l r hl hr y' :=
            hq
          rcases outerArc_eq_imp_endpointIdent l r hl hr x' y' hq' with
            hxy | hends | hends
          · have hvalues := congrArg Subtype.val hxy
            have : x = y := Subtype.ext hvalues
            subst y
            rfl
          · have hx :
                x =
                  (⟨0, by
                    constructor
                    · rfl
                    · positivity⟩ :
                    Set.Icc (0 : ℝ) (0 + (l + r))) :=
              Subtype.ext hends.1
            have hy :
                y =
                  (⟨0 + (l + r), by
                    constructor
                    · positivity
                    · rfl⟩ :
                    Set.Icc (0 : ℝ) (0 + (l + r))) := by
              apply Subtype.ext
              simpa only [zero_add] using hends.2
            rw [hx, hy]
            exact Quot.sound AddCircle.EndpointIdent.mk
          · have hx :
                x =
                  (⟨0 + (l + r), by
                    constructor
                    · positivity
                    · rfl⟩ :
                    Set.Icc (0 : ℝ) (0 + (l + r))) := by
              apply Subtype.ext
              simpa only [zero_add] using hends.1
            have hy :
                y =
                  (⟨0, by
                    constructor
                    · rfl
                    · positivity⟩ :
                    Set.Icc (0 : ℝ) (0 + (l + r))) :=
              Subtype.ext hends.2
            rw [hx, hy]
            exact (Quot.sound AddCircle.EndpointIdent.mk).symm
theorem outerBoundaryQuotMap_bijective :
    Function.Bijective (outerBoundaryQuotMap l r hl hr) :=
  ⟨outerBoundaryQuotMap_injective l r hl hr,
    outerBoundaryQuotMap_surjective l r hl hr⟩
noncomputable def outerBoundaryQuotHomeomorph :
    Quot (AddCircle.EndpointIdent (l + r : ℝ) 0) ≃ₜ boundary :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (outerBoundaryQuotMap l r hl hr)
      (outerBoundaryQuotMap_bijective l r hl hr))
    (outerBoundaryQuotMap l r hl hr).continuous
@[simp]
theorem outerBoundaryQuotHomeomorph_mk
    (x : Set.Icc (0 : ℝ) (0 + (l + r))) :
    outerBoundaryQuotHomeomorph l r hl hr (Quot.mk _ x) =
      outerEndpointArc l r hl hr x :=
  rfl
noncomputable def outerAddCircleHomeomorph :
    AddCircle (l + r : ℝ) ≃ₜ boundary := by
  letI : Fact (0 < (l + r : ℝ)) := ⟨by positivity⟩
  exact
    (AddCircle.homeoIccQuot (l + r : ℝ) 0).trans
      (outerBoundaryQuotHomeomorph l r hl hr)
noncomputable def outerBoundaryHomeomorph : Circle ≃ₜ boundary :=
  (AddCircle.homeomorphCircle
      (by positivity : (l + r : ℝ) ≠ 0)).symm.trans
    (outerAddCircleHomeomorph l r hl hr)
end OuterBoundary
theorem outerAddCircleHomeomorph_apply_of_mem_Ico
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (x : ℝ) (hx : x ∈ Set.Ico 0 (l + r : ℝ)) :
    outerAddCircleHomeomorph l r hl hr
        (x : AddCircle (l + r : ℝ)) =
      outerArc l r hl hr
        ⟨x, ⟨hx.1, hx.2.le⟩⟩ := by
  letI : Fact (0 < (l + r : ℝ)) := ⟨by positivity⟩
  unfold outerAddCircleHomeomorph
  simp only [Homeomorph.trans_apply]
  have hsource :
      (AddCircle.homeoIccQuot (l + r : ℝ) 0)
          (x : AddCircle (l + r : ℝ)) =
        Quot.mk _
          (⟨x, hx.1, by simpa only [zero_add] using hx.2.le⟩ :
            Set.Icc (0 : ℝ) (0 + (l + r))) := by
    change Quot.mk _
      (Set.inclusion Set.Ico_subset_Icc_self
        (AddCircle.equivIco (l + r : ℝ) 0
          (x : AddCircle (l + r : ℝ)))) = _
    rw [AddCircle.equivIco, QuotientAddGroup.equivIcoMod_coe]
    apply congrArg (Quot.mk _)
    apply Subtype.ext
    exact (toIcoMod_eq_self (Fact.out : 0 < (l + r : ℝ))).2
      (by simpa only [zero_add] using hx)
  rw [hsource, outerBoundaryQuotHomeomorph_mk,
    outerEndpointArc_apply]
theorem outerBoundaryHomeomorph_exp_of_mem_Ico
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (x : ℝ) (hx : x ∈ Set.Ico 0 (l + r : ℝ)) :
    outerBoundaryHomeomorph l r hl hr
        (Circle.exp (2 * Real.pi / (l + r) * x)) =
      outerArc l r hl hr
        ⟨x, ⟨hx.1, hx.2.le⟩⟩ := by
  have hperiod : (l + r : ℝ) ≠ 0 := by positivity
  rw [show
      Circle.exp (2 * Real.pi / (l + r) * x) =
        AddCircle.homeomorphCircle hperiod
          (x : AddCircle (l + r : ℝ)) by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]]
  unfold outerBoundaryHomeomorph
  simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  exact outerAddCircleHomeomorph_apply_of_mem_Ico l r hl hr x hx
theorem outerBoundaryHomeomorph_exp_of_mem_Icc
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (x : ℝ) (hx : x ∈ Set.Icc 0 (l + r : ℝ)) :
    outerBoundaryHomeomorph l r hl hr
        (Circle.exp (2 * Real.pi / (l + r) * x)) =
      outerArc l r hl hr ⟨x, hx⟩ := by
  by_cases hxLast : x = (l + r : ℝ)
  · subst x
    have hperiod : (l + r : ℝ) ≠ 0 := by positivity
    have hexp :
        Circle.exp
            (2 * Real.pi / (l + r : ℝ) * (l + r : ℝ)) =
          Circle.exp (2 * Real.pi / (l + r : ℝ) * 0) := by
      apply Circle.exp_eq_exp.mpr
      refine ⟨1, ?_⟩
      field_simp [hperiod]
      ring
    rw [hexp]
    rw [outerBoundaryHomeomorph_exp_of_mem_Ico
      l r hl hr 0 (by constructor <;> positivity)]
    exact outerArc_endpoints l r hl hr
  · apply outerBoundaryHomeomorph_exp_of_mem_Ico
    exact ⟨hx.1, lt_of_le_of_ne hx.2 hxLast⟩
def polygonSideParameter {n : ℕ} (i : Fin n) (t : unitInterval) :
    Set.Icc (0 : ℝ) n :=
  ⟨(i : ℝ) + (t : ℝ), by
    constructor
    · exact add_nonneg (Nat.cast_nonneg i) t.property.1
    · have hi : (i : ℝ) + 1 ≤ n := by
        exact_mod_cast i.isLt
      linarith [t.property.2]⟩
def sourceSideParameter
    (l r : ℕ) (i : Fin (l + r)) (t : unitInterval) :
    Set.Icc (0 : ℝ) ((l : ℝ) + r) :=
  ⟨(i : ℝ) + (t : ℝ), by
    have h := (polygonSideParameter i t).2
    change
      0 ≤ (i : ℝ) + (t : ℝ) ∧
        (i : ℝ) + (t : ℝ) ≤ (l + r : ℕ) at h
    change
      0 ≤ (i : ℝ) + (t : ℝ) ∧
        (i : ℝ) + (t : ℝ) ≤ (l : ℝ) + r
    simpa only [Nat.cast_add] using h⟩
noncomputable def sourceCellHomeomorph
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    PolygonCell (l + r) ≃ₜ square :=
  cellSquareHomeomorph (outerBoundaryHomeomorph l r hl hr)
theorem sourceCellHomeomorph_ofCircle_exp
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (x : ℝ) (hx : x ∈ Set.Icc 0 (l + r : ℝ)) :
    sourceCellHomeomorph l r hl hr
        (PolygonCell.ofCircle (l + r)
          (Circle.exp (2 * Real.pi / (l + r) * x))) =
      boundaryInclusion (outerArc l r hl hr ⟨x, hx⟩) := by
  rw [sourceCellHomeomorph, cellSquareHomeomorph_ofCircle,
    outerBoundaryHomeomorph_exp_of_mem_Icc]
theorem sourceCellHomeomorph_side
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (i : Fin (l + r)) (t : unitInterval) :
    sourceCellHomeomorph l r hl hr (PolygonCell.side i t) =
      boundaryInclusion
        (outerArc l r hl hr (sourceSideParameter l r i t)) := by
  change
    sourceCellHomeomorph l r hl hr
        (PolygonCell.ofCircle (l + r)
          (Circle.exp (PolygonCell.sideAngle i t))) = _
  have hangle :
      PolygonCell.sideAngle i t =
        2 * Real.pi / (l + r : ℝ) *
          ((i : ℝ) + (t : ℝ)) := by
    unfold PolygonCell.sideAngle
    push_cast
    ring
  rw [hangle]
  exact sourceCellHomeomorph_ofCircle_exp l r hl hr
    ((i : ℝ) + (t : ℝ)) (sourceSideParameter l r i t).2
theorem boundaryInclusion_finalOldArc_polygonSide
    (l : ℕ) (hl : 0 < l) (i : Fin l) (t : unitInterval) :
    boundaryInclusion
        (finalOldArc l hl (polygonSideParameter i t)) =
      leftPlacement
        (finalSideCellHomeomorph l hl
          (PolygonCell.side (Fin.castAdd 1 i) t)) := by
  apply Subtype.ext
  change
    (leftPlacement
        (finalOldArcLocal l hl (polygonSideParameter i t))).1 =
      (leftPlacement
        (finalSideCellHomeomorph l hl
          (PolygonCell.side (Fin.castAdd 1 i) t))).1
  apply congrArg Subtype.val
  apply congrArg leftPlacement
  rw [finalOldArcLocal_apply, PolygonCell.side]
  apply congrArg (finalSideCellHomeomorph l hl)
  apply PolygonCell.ext
  apply congrArg (fun z : Circle ↦ (z : ℂ))
  apply congrArg Circle.exp
  unfold PolygonCell.sideAngle polygonSideParameter
  simp only [Fin.val_castAdd]
  push_cast
  ring
theorem boundaryInclusion_firstOldArc_polygonSide
    (r : ℕ) (hr : 0 < r) (i : Fin r) (t : unitInterval) :
    boundaryInclusion
        (firstOldArc r hr (polygonSideParameter i t)) =
      rightPlacement
        (firstSideCellHomeomorph r hr
          (PolygonCell.side (i.addNat 1) t)) := by
  apply Subtype.ext
  change
    (rightPlacement
        (firstOldArcLocal r hr (polygonSideParameter i t))).1 =
      (rightPlacement
        (firstSideCellHomeomorph r hr
          (PolygonCell.side (i.addNat 1) t))).1
  apply congrArg Subtype.val
  apply congrArg rightPlacement
  rw [firstOldArcLocal_apply, PolygonCell.side]
  apply congrArg (firstSideCellHomeomorph r hr)
  apply PolygonCell.ext
  apply congrArg (fun z : Circle ↦ (z : ℂ))
  apply congrArg Circle.exp
  unfold PolygonCell.sideAngle polygonSideParameter
  simp only [Fin.val_addNat]
  push_cast
  ring
theorem outerArc_source_left_side
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (i : Fin l) (t : unitInterval) :
    outerArc l r hl hr
        (sourceSideParameter l r (Fin.castAdd r i) t) =
      finalOldArc l hl (polygonSideParameter i t) := by
  have hx :
      (sourceSideParameter l r (Fin.castAdd r i) t).1 ≤ l := by
    change (i : ℝ) + (t : ℝ) ≤ l
    exact (polygonSideParameter i t).2.2
  rw [outerArc_apply_of_le l r hl hr _ hx]
  apply congrArg (finalOldArc l hl)
  apply Subtype.ext
  rfl
theorem outerArc_source_right_side
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (i : Fin r) (t : unitInterval) :
    outerArc l r hl hr
        (sourceSideParameter l r (Fin.natAdd l i) t) =
      firstOldArc r hr (polygonSideParameter i t) := by
  let x :=
    sourceSideParameter l r (Fin.natAdd l i) t
  let s := polygonSideParameter i t
  by_cases hsZero : s.1 = 0
  · have hxLe : x.1 ≤ l := by
      dsimp [x, sourceSideParameter, s, polygonSideParameter] at hsZero ⊢
      simp only [Nat.cast_add]
      linarith
    rw [outerArc_apply_of_le l r hl hr x hxLe]
    have hxLast :
        (⟨x.1, ⟨x.2.1, hxLe⟩⟩ : Set.Icc (0 : ℝ) l) =
          ⟨l, by simp⟩ := by
      apply Subtype.ext
      dsimp [x, sourceSideParameter, s, polygonSideParameter] at hsZero ⊢
      simp only [Nat.cast_add]
      linarith
    rw [hxLast, finalOldArc_last_eq_firstOldArc_zero l r hl hr]
    apply congrArg (firstOldArc r hr)
    apply Subtype.ext
    exact hsZero.symm
  · have hsPos : 0 < s.1 :=
      lt_of_le_of_ne s.2.1 (Ne.symm hsZero)
    have hxNot : ¬x.1 ≤ l := by
      dsimp [x, sourceSideParameter, s, polygonSideParameter] at hsPos ⊢
      simp only [Nat.cast_add]
      linarith
    rw [outerArc_apply_of_not_le l r hl hr x hxNot]
    apply congrArg (firstOldArc r hr)
    apply Subtype.ext
    dsimp [x, sourceSideParameter, s, polygonSideParameter]
    simp only [Nat.cast_add]
    ring
theorem sourceCellHomeomorph_left_side
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (i : Fin l) (t : unitInterval) :
    sourceCellHomeomorph l r hl hr
        (PolygonCell.side (Fin.castAdd r i) t) =
      leftPlacement
        (finalSideCellHomeomorph l hl
          (PolygonCell.side (Fin.castAdd 1 i) t)) := by
  rw [sourceCellHomeomorph_side,
    outerArc_source_left_side,
    boundaryInclusion_finalOldArc_polygonSide]
theorem sourceCellHomeomorph_right_side
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (i : Fin r) (t : unitInterval) :
    sourceCellHomeomorph l r hl hr
        (PolygonCell.side (Fin.natAdd l i) t) =
      rightPlacement
        (firstSideCellHomeomorph r hr
          (PolygonCell.side (i.addNat 1) t)) := by
  rw [sourceCellHomeomorph_side,
    outerArc_source_right_side,
    boundaryInclusion_firstOldArc_polygonSide]
@[simp]
theorem paramChildGluingHomeomorph_mk_inl
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (z : PolygonCell (l + 1)) :
    paramChildGluingHomeomorph l r hl hr
        (@Quotient.mk'' (ChildPair l r)
          (paramChildSeamSetoid l r) (.inl z)) =
      leftPlacement (finalSideCellHomeomorph l hl z) :=
  rfl
@[simp]
theorem paramChildGluingHomeomorph_mk_inr
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (z : PolygonCell (r + 1)) :
    paramChildGluingHomeomorph l r hl hr
        (@Quotient.mk'' (ChildPair l r)
          (paramChildSeamSetoid l r) (.inr z)) =
      rightPlacement (firstSideCellHomeomorph r hr z) :=
  rfl
noncomputable def sourceChildGluingHomeomorph
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    PolygonCell (l + r) ≃ₜ ParamChildGluing l r :=
  (sourceCellHomeomorph l r hl hr).trans
    (paramChildGluingHomeomorph l r hl hr).symm
theorem sourceChildGluingHomeomorph_left_side
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (i : Fin l) (t : unitInterval) :
    sourceChildGluingHomeomorph l r hl hr
        (PolygonCell.side (Fin.castAdd r i) t) =
      @Quotient.mk'' (ChildPair l r)
        (paramChildSeamSetoid l r)
        (.inl (PolygonCell.side (Fin.castAdd 1 i) t)) := by
  apply (paramChildGluingHomeomorph l r hl hr).injective
  rw [sourceChildGluingHomeomorph, Homeomorph.trans_apply,
    Homeomorph.apply_symm_apply,
    paramChildGluingHomeomorph_mk_inl,
    sourceCellHomeomorph_left_side]
theorem sourceChildGluingHomeomorph_right_side
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (i : Fin r) (t : unitInterval) :
    sourceChildGluingHomeomorph l r hl hr
        (PolygonCell.side (Fin.natAdd l i) t) =
      @Quotient.mk'' (ChildPair l r)
        (paramChildSeamSetoid l r)
        (.inr (PolygonCell.side (i.addNat 1) t)) := by
  apply (paramChildGluingHomeomorph l r hl hr).injective
  rw [sourceChildGluingHomeomorph, Homeomorph.trans_apply,
    Homeomorph.apply_symm_apply,
    paramChildGluingHomeomorph_mk_inr,
    sourceCellHomeomorph_right_side]
end DiskSquare
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ClassificationOfSurfaces.FiniteCyclicP2Realization -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
namespace FiniteCyclicPresentation
open SurfaceCellComplex
namespace P2
theorem sourceBoundaryLength_eq_cutLength
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    (P.boundary cut.face.face).length =
      cut.left.length + cut.right.length := by
  obtain ⟨k, hk⟩ := cut.boundary_rotated
  have hlength := congrArg List.length hk
  rw [List.length_rotate, List.length_append] at hlength
  exact (P.orientedBoundary_length cut.face).symm.trans hlength
noncomputable def positiveCutRotation
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) : ℕ :=
  Classical.choose (show
    (cut.left ++ cut.right).IsRotated
      (P.boundary cut.face.face) by
    have h := cut.boundary_rotated.symm
    simpa [orientedBoundary, horientation] using h)
theorem rotate_cutBoundary_eq_sourceBoundary
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    (cut.left ++ cut.right).rotate
        (positiveCutRotation P cut horientation) =
      P.boundary cut.face.face :=
  Classical.choose_spec (show
    (cut.left ++ cut.right).IsRotated
      (P.boundary cut.face.face) by
    have h := cut.boundary_rotated.symm
    simpa [orientedBoundary, horientation] using h)
theorem positive_split_boundary_selected_length
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    ((split P cut).boundary (oldFace P cut cut.face.face)).length =
      cut.left.length + 1 := by
  calc
    ((split P cut).boundary
        (oldFace P cut cut.face.face)).length =
        (selectedBoundary P cut).length :=
      congrArg List.length (split_boundary_selected P cut)
    _ = cut.left.length + 1 := by
      rw [selectedBoundary_of_orientation_false P cut horientation]
      simp [retainWord]
theorem positive_split_boundary_right_length
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    ((split P cut).boundary (rightFace P cut)).length =
      cut.right.length + 1 := by
  calc
    ((split P cut).boundary (rightFace P cut)).length =
        (rightBoundary P cut).length :=
      congrArg List.length (split_boundary_right P cut)
    _ = cut.right.length + 1 := by
      rw [rightBoundary_of_orientation_false P cut horientation]
      simp [retainWord, Nat.add_comm]
def positiveSelectedFreshIndex
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    Fin ((split P cut).boundary
      (oldFace P cut cut.face.face)).length :=
  ⟨cut.left.length, by
    rw [positive_split_boundary_selected_length P cut horientation]
    omega⟩
@[simp]
theorem positiveSelectedFreshIndex_val
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    (positiveSelectedFreshIndex P cut horientation).val =
      cut.left.length :=
  rfl
def positiveRightFreshIndex
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    Fin ((split P cut).boundary (rightFace P cut)).length :=
  ⟨0, by
    rw [positive_split_boundary_right_length P cut horientation]
    omega⟩
@[simp]
theorem positiveRightFreshIndex_val
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    (positiveRightFreshIndex P cut horientation).val = 0 :=
  rfl
def positiveSelectedFreshOccurrence
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    (split P cut).BoundaryOccurrence :=
  ⟨oldFace P cut cut.face.face,
    positiveSelectedFreshIndex P cut horientation⟩
def positiveRightFreshOccurrence
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    (split P cut).BoundaryOccurrence :=
  ⟨rightFace P cut, positiveRightFreshIndex P cut horientation⟩
theorem positiveSelectedBoundary_get_fresh
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    (selectedBoundary P cut).get
        ⟨cut.left.length, by
          rw [selectedBoundary_of_orientation_false P cut horientation]
          unfold retainWord
          simp⟩ =
      .pos (freshEdge P) := by
  rw [List.get_of_eq
    (selectedBoundary_of_orientation_false P cut horientation)]
  simp [retainWord]
theorem positiveRightBoundary_get_fresh
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    (rightBoundary P cut).get
        ⟨0, by
          rw [rightBoundary_of_orientation_false P cut horientation]
          simp⟩ =
      .neg (freshEdge P) := by
  rw [List.get_of_eq
    (rightBoundary_of_orientation_false P cut horientation)]
  rfl
@[simp]
theorem positiveSelectedFreshOccurrence_dart
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    (positiveSelectedFreshOccurrence P cut horientation).dart =
      .pos (freshEdge P) := by
  rw [positiveSelectedFreshOccurrence, BoundaryOccurrence.dart_mk]
  rw [List.get_of_eq (split_boundary_selected P cut)]
  change
    (selectedBoundary P cut).get
        ⟨cut.left.length, by
          rw [selectedBoundary_of_orientation_false P cut horientation]
          unfold retainWord
          simp⟩ =
      (SignedDart.pos (freshEdge P) :
        SignedDart (Fin (P.edgeCount + 1)))
  simpa only [positiveSelectedFreshIndex_val] using
    positiveSelectedBoundary_get_fresh P cut horientation
@[simp]
theorem positiveRightFreshOccurrence_dart
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    (positiveRightFreshOccurrence P cut horientation).dart =
      .neg (freshEdge P) := by
  rw [positiveRightFreshOccurrence, BoundaryOccurrence.dart_mk]
  rw [List.get_of_eq (split_boundary_right P cut)]
  change
    (rightBoundary P cut).get
        ⟨0, by
          rw [rightBoundary_of_orientation_false P cut horientation]
          simp⟩ =
      (SignedDart.neg (freshEdge P) :
        SignedDart (Fin (P.edgeCount + 1)))
  simpa only [positiveRightFreshIndex_val] using
    positiveRightBoundary_get_fresh P cut horientation
@[simp]
theorem positiveSelectedFreshOccurrence_edge
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    (positiveSelectedFreshOccurrence P cut horientation).edge =
      freshEdge P := by
  rw [BoundaryOccurrence.edge,
    positiveSelectedFreshOccurrence_dart]
  rfl
@[simp]
theorem positiveRightFreshOccurrence_edge
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    (positiveRightFreshOccurrence P cut horientation).edge =
      freshEdge P := by
  rw [BoundaryOccurrence.edge,
    positiveRightFreshOccurrence_dart]
  rfl
theorem positiveSelectedFreshOccurrence_ne_right
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    positiveSelectedFreshOccurrence P cut horientation ≠
      positiveRightFreshOccurrence P cut horientation := by
  intro h
  have hface := congrArg Sigma.fst h
  have hval := congrArg Fin.val hface
  change cut.face.face.val = P.faces.length at hval
  exact (Nat.ne_of_lt cut.face.face.isLt) hval
theorem positiveFresh_not_boundary
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    ¬(split P cut).IsBoundaryEdge (freshEdge P) := by
  change ¬ (split P cut).edgeMultiplicity _ = 1
  rw [edgeMultiplicity_split_freshEdge]
  norm_num
def positiveFreshPairing
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    (split P cut).BoundaryPairing where
  source := positiveSelectedFreshOccurrence P cut horientation
  target := positiveRightFreshOccurrence P cut horientation
  source_ne_target :=
    positiveSelectedFreshOccurrence_ne_right P cut horientation
  source_not_boundary := by
    rw [positiveSelectedFreshOccurrence_edge]
    exact positiveFresh_not_boundary P cut
  target_not_boundary := by
    rw [positiveRightFreshOccurrence_edge]
    exact positiveFresh_not_boundary P cut
  direction := .opposite
  compatible := by
    rw [positiveRightFreshOccurrence_dart,
      positiveSelectedFreshOccurrence_dart]
    rfl
noncomputable def positiveSelectedChildCellHomeomorph
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    PolygonCell (cut.left.length + 1) ≃ₜ
      PolygonCell
        ((split P cut).boundary
          (oldFace P cut cut.face.face)).length :=
  PolygonCell.rotateHomeomorph
    (positive_split_boundary_selected_length P cut horientation).symm 0
noncomputable def positiveRightChildCellHomeomorph
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    PolygonCell (cut.right.length + 1) ≃ₜ
      PolygonCell ((split P cut).boundary (rightFace P cut)).length :=
  PolygonCell.rotateHomeomorph
    (positive_split_boundary_right_length P cut horientation).symm 0
def positiveSelectedChildSideIndex
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (i : Fin (cut.left.length + 1)) :
    Fin ((split P cut).boundary
      (oldFace P cut cut.face.face)).length :=
  ⟨i.val, by
    rw [positive_split_boundary_selected_length P cut horientation]
    exact i.isLt⟩
def positiveRightChildSideIndex
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (i : Fin (cut.right.length + 1)) :
    Fin ((split P cut).boundary (rightFace P cut)).length :=
  ⟨i.val, by
    rw [positive_split_boundary_right_length P cut horientation]
    exact i.isLt⟩
@[simp]
theorem positiveSelectedChildCellHomeomorph_side
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (i : Fin (cut.left.length + 1)) (t : unitInterval) :
    positiveSelectedChildCellHomeomorph P cut horientation
        (PolygonCell.side i t) =
      PolygonCell.side
        (positiveSelectedChildSideIndex P cut horientation i) t := by
  rw [positiveSelectedChildCellHomeomorph]
  have hpos :
      0 <
        ((split P cut).boundary
          (oldFace P cut cut.face.face)).length := by
    rw [positive_split_boundary_selected_length P cut horientation]
    omega
  rw [PolygonCell.rotateHomeomorph_side_of_eq
    (positive_split_boundary_selected_length P cut horientation).symm
    hpos 0 i t]
  congr 2
  apply Fin.ext
  simp only [Fin.val_mk,
    positiveSelectedChildSideIndex]
  apply Nat.mod_eq_of_lt
  rw [positive_split_boundary_selected_length P cut horientation]
  simpa using i.isLt
@[simp]
theorem positiveRightChildCellHomeomorph_side
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (i : Fin (cut.right.length + 1)) (t : unitInterval) :
    positiveRightChildCellHomeomorph P cut horientation
        (PolygonCell.side i t) =
      PolygonCell.side
        (positiveRightChildSideIndex P cut horientation i) t := by
  rw [positiveRightChildCellHomeomorph]
  have hpos :
      0 < ((split P cut).boundary (rightFace P cut)).length := by
    rw [positive_split_boundary_right_length P cut horientation]
    omega
  rw [PolygonCell.rotateHomeomorph_side_of_eq
    (positive_split_boundary_right_length P cut horientation).symm
    hpos 0 i t]
  congr 2
  apply Fin.ext
  simp only [Fin.val_mk,
    positiveRightChildSideIndex]
  apply Nat.mod_eq_of_lt
  rw [positive_split_boundary_right_length P cut horientation]
  simpa using i.isLt
noncomputable def positiveChildPairPreMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    DiskSquare.ChildPair cut.left.length cut.right.length →
      (split P cut).PolygonalPreRealization :=
  Sum.elim
    (fun z =>
      ⟨oldFace P cut cut.face.face,
        positiveSelectedChildCellHomeomorph P cut horientation z⟩)
    (fun z =>
      ⟨rightFace P cut,
        positiveRightChildCellHomeomorph P cut horientation z⟩)
theorem continuous_positiveChildPairPreMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    Continuous (positiveChildPairPreMap P cut horientation) := by
  apply Continuous.sumElim
  · change Continuous (fun z =>
      (⟨oldFace P cut cut.face.face,
        positiveSelectedChildCellHomeomorph P cut horientation z⟩ :
          (split P cut).PolygonalPreRealization))
    exact continuous_sigmaMk.comp
      (positiveSelectedChildCellHomeomorph P cut horientation).continuous
  · change Continuous (fun z =>
      (⟨rightFace P cut,
        positiveRightChildCellHomeomorph P cut horientation z⟩ :
          (split P cut).PolygonalPreRealization))
    exact continuous_sigmaMk.comp
      (positiveRightChildCellHomeomorph P cut horientation).continuous
@[simp]
theorem positiveChildPairPreMap_inl
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (z : PolygonCell (cut.left.length + 1)) :
    positiveChildPairPreMap P cut horientation (.inl z) =
      ⟨oldFace P cut cut.face.face,
        positiveSelectedChildCellHomeomorph P cut horientation z⟩ :=
  rfl
@[simp]
theorem positiveChildPairPreMap_inr
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (z : PolygonCell (cut.right.length + 1)) :
    positiveChildPairPreMap P cut horientation (.inr z) =
      ⟨rightFace P cut,
        positiveRightChildCellHomeomorph P cut horientation z⟩ :=
  rfl
noncomputable def positiveChildPairMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (validP : P.IsSurfaceValid) :
    DiskSquare.ChildPair cut.left.length cut.right.length →
      (split P cut).PolygonalRealization
        (split_isSurfaceValid P cut validP) :=
  (split P cut).polygonalMk (split_isSurfaceValid P cut validP) ∘
    positiveChildPairPreMap P cut horientation
theorem continuous_positiveChildPairMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (validP : P.IsSurfaceValid) :
    Continuous (positiveChildPairMap P cut horientation validP) :=
  ((split P cut).continuous_polygonalMk
      (split_isSurfaceValid P cut validP)).comp
    (continuous_positiveChildPairPreMap P cut horientation)
theorem positiveChildPairPreMap_fresh_inl
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (t : unitInterval) :
    positiveChildPairPreMap P cut horientation
        (.inl (PolygonCell.side (Fin.last cut.left.length) t)) =
      ((split P cut).occurrenceSide
        (positiveSelectedFreshOccurrence P cut horientation)).point t := by
  rw [positiveChildPairPreMap_inl,
    positiveSelectedChildCellHomeomorph_side]
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    congr 2
theorem positiveChildPairPreMap_fresh_inr
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (t : unitInterval) :
    positiveChildPairPreMap P cut horientation
        (.inr
          (PolygonCell.side (0 : Fin (cut.right.length + 1)) t)) =
      ((split P cut).occurrenceSide
        (positiveRightFreshOccurrence P cut horientation)).point t := by
  rw [positiveChildPairPreMap_inr,
    positiveRightChildCellHomeomorph_side]
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    congr 2
theorem positiveChildPairMap_fresh_seam
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (validP : P.IsSurfaceValid) (t : unitInterval) :
    positiveChildPairMap P cut horientation validP
        (.inl (PolygonCell.side (Fin.last cut.left.length) t)) =
      positiveChildPairMap P cut horientation validP
        (.inr
          (PolygonCell.side (0 : Fin (cut.right.length + 1))
            (unitInterval.symm t))) := by
  simp only [positiveChildPairMap, Function.comp_apply]
  rw [positiveChildPairPreMap_fresh_inl,
    positiveChildPairPreMap_fresh_inr]
  simpa [positiveFreshPairing,
      PolygonGluing.Identification.parameter,
      PolygonGluing.ParameterDirection.homeomorph_opposite_apply] using
    (split P cut).polygonalMk_pairing_eq
      (split_isSurfaceValid P cut validP)
      (positiveFreshPairing P cut horientation) t
theorem positiveChildPairMap_respects
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (validP : P.IsSurfaceValid)
    {x y : DiskSquare.ChildPair cut.left.length cut.right.length}
    (hxy :
      Relation.EqvGen
        (DiskSquare.ParamChildSeamGenerator
          cut.left.length cut.right.length) x y) :
    positiveChildPairMap P cut horientation validP x =
      positiveChildPairMap P cut horientation validP y := by
  induction hxy with
  | rel _ _ h =>
      cases h with
      | glue t =>
          exact positiveChildPairMap_fresh_seam
            P cut horientation validP t
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
noncomputable def positiveChildGluingMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (validP : P.IsSurfaceValid) :
    DiskSquare.ParamChildGluing cut.left.length cut.right.length →
      (split P cut).PolygonalRealization
        (split_isSurfaceValid P cut validP) :=
  Quotient.lift
    (positiveChildPairMap P cut horientation validP)
    (fun _ _ hxy =>
      positiveChildPairMap_respects P cut horientation validP hxy)
theorem continuous_positiveChildGluingMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (validP : P.IsSurfaceValid) :
    Continuous (positiveChildGluingMap P cut horientation validP) :=
  (continuous_positiveChildPairMap P cut horientation validP).quotient_lift
    (fun _ _ hxy =>
      positiveChildPairMap_respects P cut horientation validP hxy)
@[simp]
theorem positiveChildGluingMap_mk
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (validP : P.IsSurfaceValid)
    (x : DiskSquare.ChildPair cut.left.length cut.right.length) :
    positiveChildGluingMap P cut horientation validP
        (@Quotient.mk''
          (DiskSquare.ChildPair cut.left.length cut.right.length)
          (DiskSquare.paramChildSeamSetoid
            cut.left.length cut.right.length) x) =
      positiveChildPairMap P cut horientation validP x :=
  rfl
theorem split_boundary_old_length_of_ne
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    {f : P.Face} (hface : f ≠ cut.face.face) :
    ((split P cut).boundary (oldFace P cut f)).length =
      (P.boundary f).length := by
  calc
    ((split P cut).boundary (oldFace P cut f)).length =
        (retainWord (P.boundary f)).length :=
      congrArg List.length
        (split_boundary_old_of_ne P cut hface)
    _ = (P.boundary f).length := by
      simp [retainWord]
noncomputable def retainedCellHomeomorph
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    {f : P.Face} (hface : f ≠ cut.face.face) :
    PolygonCell (P.boundary f).length ≃ₜ
      PolygonCell
        ((split P cut).boundary (oldFace P cut f)).length :=
  PolygonCell.rotateHomeomorph
    (split_boundary_old_length_of_ne P cut hface).symm 0
def retainedSideIndex
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    {f : P.Face} (hface : f ≠ cut.face.face)
    (i : Fin (P.boundary f).length) :
    Fin ((split P cut).boundary (oldFace P cut f)).length :=
  ⟨i.val, by
    rw [split_boundary_old_length_of_ne P cut hface]
    exact i.isLt⟩
@[simp]
theorem retainedCellHomeomorph_side
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    {f : P.Face} (hface : f ≠ cut.face.face)
    (i : Fin (P.boundary f).length) (t : unitInterval) :
    retainedCellHomeomorph P cut hface (PolygonCell.side i t) =
      PolygonCell.side (retainedSideIndex P cut hface i) t := by
  rw [retainedCellHomeomorph]
  have hpos :
      0 < ((split P cut).boundary (oldFace P cut f)).length := by
    rw [split_boundary_old_length_of_ne P cut hface]
    exact Nat.zero_lt_of_lt i.isLt
  rw [PolygonCell.rotateHomeomorph_side_of_eq
    (split_boundary_old_length_of_ne P cut hface).symm
    hpos 0 i t]
  congr 2
  apply Fin.ext
  simp only [Fin.val_mk, retainedSideIndex]
  apply Nat.mod_eq_of_lt
  rw [split_boundary_old_length_of_ne P cut hface]
  exact i.isLt
noncomputable def retainedFaceMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    {f : P.Face} (hface : f ≠ cut.face.face)
    (validP : P.IsSurfaceValid) :
    PolygonCell (P.boundary f).length →
      (split P cut).PolygonalRealization
        (split_isSurfaceValid P cut validP) :=
  fun z =>
    (split P cut).polygonalMk (split_isSurfaceValid P cut validP)
      ⟨oldFace P cut f, retainedCellHomeomorph P cut hface z⟩
theorem continuous_retainedFaceMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    {f : P.Face} (hface : f ≠ cut.face.face)
    (validP : P.IsSurfaceValid) :
    Continuous (retainedFaceMap P cut hface validP) :=
  ((split P cut).continuous_polygonalMk
      (split_isSurfaceValid P cut validP)).comp
    (continuous_sigmaMk.comp
      (retainedCellHomeomorph P cut hface).continuous)
theorem oldFace_injective
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    Function.Injective (oldFace P cut) := by
  intro f g hfg
  have hcast :
      f.castSucc = g.castSucc :=
    (faceEquiv P cut).injective hfg
  exact Fin.castSucc_injective _ hcast
theorem oldFace_ne_rightFace
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (f : P.Face) :
    oldFace P cut f ≠ rightFace P cut := by
  intro h
  have hindex :
      f.castSucc = Fin.last P.faces.length :=
    (faceEquiv P cut).injective h
  have hval := congrArg Fin.val hindex
  exact (Nat.ne_of_lt f.isLt) hval
noncomputable def positiveSelectedChildToGluing
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    PolygonCell
        ((split P cut).boundary
          (oldFace P cut cut.face.face)).length →
      DiskSquare.ParamChildGluing
        cut.left.length cut.right.length :=
  fun z =>
    @Quotient.mk''
      (DiskSquare.ChildPair cut.left.length cut.right.length)
      (DiskSquare.paramChildSeamSetoid
        cut.left.length cut.right.length)
      (.inl
        ((positiveSelectedChildCellHomeomorph
          P cut horientation).symm z))
theorem continuous_positiveSelectedChildToGluing
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    Continuous
      (positiveSelectedChildToGluing P cut horientation) :=
  continuous_quotient_mk'.comp
    (continuous_inl.comp
      (positiveSelectedChildCellHomeomorph
        P cut horientation).symm.continuous)
noncomputable def positiveRightChildToGluing
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    PolygonCell
        ((split P cut).boundary (rightFace P cut)).length →
      DiskSquare.ParamChildGluing
        cut.left.length cut.right.length :=
  fun z =>
    @Quotient.mk''
      (DiskSquare.ChildPair cut.left.length cut.right.length)
      (DiskSquare.paramChildSeamSetoid
        cut.left.length cut.right.length)
      (.inr
        ((positiveRightChildCellHomeomorph
          P cut horientation).symm z))
theorem continuous_positiveRightChildToGluing
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false) :
    Continuous
      (positiveRightChildToGluing P cut horientation) :=
  continuous_quotient_mk'.comp
    (continuous_inr.comp
      (positiveRightChildCellHomeomorph
        P cut horientation).symm.continuous)
@[simp]
theorem positiveSelectedChildToGluing_apply
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (z : PolygonCell (cut.left.length + 1)) :
    positiveSelectedChildToGluing P cut horientation
        (positiveSelectedChildCellHomeomorph
          P cut horientation z) =
      @Quotient.mk''
        (DiskSquare.ChildPair cut.left.length cut.right.length)
        (DiskSquare.paramChildSeamSetoid
          cut.left.length cut.right.length)
        (.inl z) := by
  simp [positiveSelectedChildToGluing]
@[simp]
theorem positiveRightChildToGluing_apply
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (z : PolygonCell (cut.right.length + 1)) :
    positiveRightChildToGluing P cut horientation
        (positiveRightChildCellHomeomorph
          P cut horientation z) =
      @Quotient.mk''
        (DiskSquare.ChildPair cut.left.length cut.right.length)
        (DiskSquare.paramChildSeamSetoid
          cut.left.length cut.right.length)
        (.inr z) := by
  simp [positiveRightChildToGluing]
noncomputable def retainedInvFaceMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    {f : P.Face} (hface : f ≠ cut.face.face)
    (validP : P.IsSurfaceValid) :
    PolygonCell
        ((split P cut).boundary (oldFace P cut f)).length →
      P.PolygonalRealization validP :=
  fun z =>
    P.polygonalMk validP
      ⟨f, (retainedCellHomeomorph P cut hface).symm z⟩
theorem continuous_retainedInvFaceMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    {f : P.Face} (hface : f ≠ cut.face.face)
    (validP : P.IsSurfaceValid) :
    Continuous (retainedInvFaceMap P cut hface validP) :=
  (P.continuous_polygonalMk validP).comp
    (continuous_sigmaMk.comp
      (retainedCellHomeomorph P cut hface).symm.continuous)
@[simp]
theorem retainedInvFaceMap_apply
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    {f : P.Face} (hface : f ≠ cut.face.face)
    (validP : P.IsSurfaceValid)
    (z : PolygonCell (P.boundary f).length) :
    retainedInvFaceMap P cut hface validP
        (retainedCellHomeomorph P cut hface z) =
      P.polygonalMk validP ⟨f, z⟩ := by
  simp [retainedInvFaceMap]
theorem targetPairing_edge_eq_source_edge
    {P : FiniteCyclicPresentation} (pairing : P.BoundaryPairing) :
    pairing.target.edge = pairing.source.edge := by
  cases hdirection : pairing.direction with
  | same =>
      have hcompatible :
          pairing.target.dart = pairing.source.dart := by
        simpa only [hdirection] using pairing.compatible
      simp only [BoundaryOccurrence.edge, hcompatible]
  | opposite =>
      have hcompatible :
          pairing.target.dart = pairing.source.dart.flip := by
        simpa only [hdirection] using pairing.compatible
      simp only [BoundaryOccurrence.edge, hcompatible,
        edgeOfDart_flip]
theorem targetPairing_direction_eq_of_source_target_eq
    {P : FiniteCyclicPresentation} (p q : P.BoundaryPairing)
    (hsource : p.source = q.source)
    (htarget : p.target = q.target) :
    p.direction = q.direction := by
  have hsourceDart :=
    congrArg BoundaryOccurrence.dart hsource
  have htargetDart :=
    congrArg BoundaryOccurrence.dart htarget
  cases hp : p.direction <;> cases hq : q.direction
  · rfl
  · have hpcompatible :
        p.target.dart = p.source.dart := by
      simpa only [hp] using p.compatible
    have hqcompatible :
        q.target.dart = q.source.dart.flip := by
      simpa only [hq] using q.compatible
    have hbad : p.source.dart = p.source.dart.flip := by
      calc
        p.source.dart = p.target.dart := hpcompatible.symm
        _ = q.target.dart := htargetDart
        _ = q.source.dart.flip := hqcompatible
        _ = p.source.dart.flip :=
          congrArg SignedDart.flip hsourceDart.symm
    cases hdart : p.source.dart <;>
      simp [hdart, SignedDart.flip] at hbad
  · have hpcompatible :
        p.target.dart = p.source.dart.flip := by
      simpa only [hp] using p.compatible
    have hqcompatible :
        q.target.dart = q.source.dart := by
      simpa only [hq] using q.compatible
    have hbad : p.source.dart.flip = p.source.dart := by
      calc
        p.source.dart.flip = p.target.dart := hpcompatible.symm
        _ = q.target.dart := htargetDart
        _ = q.source.dart := hqcompatible
        _ = p.source.dart := hsourceDart.symm
    cases hdart : p.source.dart <;>
      simp [hdart, SignedDart.flip] at hbad
  · rfl
theorem targetPairing_eq_of_source_target_direction_eq
    {P : FiniteCyclicPresentation} (p q : P.BoundaryPairing)
    (hsource : p.source = q.source)
    (htarget : p.target = q.target)
    (hdirection : p.direction = q.direction) :
    p = q := by
  cases p
  cases q
  simp_all
theorem positiveFreshOccurrence_cases
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (validP : P.IsSurfaceValid)
    (q : (split P cut).BoundaryOccurrence)
    (hedge : q.edge = freshEdge P) :
    q = positiveSelectedFreshOccurrence P cut horientation ∨
      q = positiveRightFreshOccurrence P cut horientation := by
  by_cases hselected :
      q = positiveSelectedFreshOccurrence P cut horientation
  · exact Or.inl hselected
  · let validQ := split_isSurfaceValid P cut validP
    obtain ⟨_partner, _hpartner, hunique⟩ :=
      validQ.exists_unique_partner
        (positiveSelectedFreshOccurrence P cut horientation)
        (by
          rw [positiveSelectedFreshOccurrence_edge]
          exact positiveFresh_not_boundary P cut)
    have hqcondition :
        positiveSelectedFreshOccurrence P cut horientation ≠ q ∧
          q.edge =
            (positiveSelectedFreshOccurrence
              P cut horientation).edge := by
      constructor
      · exact Ne.symm hselected
      · rw [positiveSelectedFreshOccurrence_edge]
        exact hedge
    have hrightcondition :
        positiveSelectedFreshOccurrence P cut horientation ≠
            positiveRightFreshOccurrence P cut horientation ∧
          (positiveRightFreshOccurrence
              P cut horientation).edge =
            (positiveSelectedFreshOccurrence
              P cut horientation).edge := by
      constructor
      · exact positiveSelectedFreshOccurrence_ne_right
          P cut horientation
      · rw [positiveRightFreshOccurrence_edge,
          positiveSelectedFreshOccurrence_edge]
    exact Or.inr
      ((hunique q hqcondition).trans
        (hunique
          (positiveRightFreshOccurrence P cut horientation)
          hrightcondition).symm)
theorem positiveChildGluingMap_selectedChildToGluing
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (validP : P.IsSurfaceValid)
    (z : PolygonCell
      ((split P cut).boundary
        (oldFace P cut cut.face.face)).length) :
    positiveChildGluingMap P cut horientation validP
        (positiveSelectedChildToGluing
          P cut horientation z) =
      (split P cut).polygonalMk
        (split_isSurfaceValid P cut validP)
        ⟨oldFace P cut cut.face.face, z⟩ := by
  rw [positiveSelectedChildToGluing,
    positiveChildGluingMap_mk]
  simp [positiveChildPairMap,
    positiveChildPairPreMap, Function.comp_apply]
theorem positiveChildGluingMap_rightChildToGluing
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (validP : P.IsSurfaceValid)
    (z : PolygonCell
      ((split P cut).boundary (rightFace P cut)).length) :
    positiveChildGluingMap P cut horientation validP
        (positiveRightChildToGluing
          P cut horientation z) =
      (split P cut).polygonalMk
        (split_isSurfaceValid P cut validP)
        ⟨rightFace P cut, z⟩ := by
  rw [positiveRightChildToGluing,
    positiveChildGluingMap_mk]
  simp [positiveChildPairMap,
    positiveChildPairPreMap, Function.comp_apply]
def flipFaceIndexEquiv
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    Fin (P.faces.length + 1) ≃ Fin (P.faces.length + 1) :=
  Equiv.swap cut.face.face.castSucc (Fin.last P.faces.length)
def flipFaceEquiv
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    (split P cut.flip).Face ≃ (split P cut).Face :=
  ((faceEquiv P cut.flip).symm.trans
    (flipFaceIndexEquiv P cut)).trans
      (faceEquiv P cut)
@[simp]
theorem flipFaceEquiv_old_selected
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    flipFaceEquiv P cut
        (oldFace P cut.flip cut.face.face) =
      rightFace P cut := by
  simp [flipFaceEquiv, flipFaceIndexEquiv,
    oldFace, rightFace]
@[simp]
theorem flipFaceEquiv_right
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    flipFaceEquiv P cut (rightFace P cut.flip) =
      oldFace P cut cut.face.face := by
  simp [flipFaceEquiv, flipFaceIndexEquiv,
    oldFace, rightFace]
@[simp]
theorem flipFaceEquiv_old_of_ne
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    {f : P.Face} (hface : f ≠ cut.face.face) :
    flipFaceEquiv P cut (oldFace P cut.flip f) =
      oldFace P cut f := by
  have hselected :
      f.castSucc ≠ cut.face.face.castSucc := by
    exact fun h =>
      hface (Fin.castSucc_injective _ h)
  have hlast :
      f.castSucc ≠ Fin.last P.faces.length :=
    Fin.castSucc_ne_last f
  simp [flipFaceEquiv, flipFaceIndexEquiv,
    oldFace, Equiv.swap_apply_of_ne_of_ne
      hselected hlast]
def swapFaceEquiv
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    (split P cut.swap).Face ≃ (split P cut).Face :=
  ((faceEquiv P cut.swap).symm.trans
    (flipFaceIndexEquiv P cut)).trans
      (faceEquiv P cut)
@[simp]
theorem swapFaceEquiv_old_selected
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    swapFaceEquiv P cut
        (oldFace P cut.swap cut.face.face) =
      rightFace P cut := by
  simp [swapFaceEquiv, flipFaceIndexEquiv,
    oldFace, rightFace]
@[simp]
theorem swapFaceEquiv_right
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    swapFaceEquiv P cut (rightFace P cut.swap) =
      oldFace P cut cut.face.face := by
  simp [swapFaceEquiv, flipFaceIndexEquiv,
    oldFace, rightFace]
@[simp]
theorem swapFaceEquiv_old_of_ne
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    {f : P.Face} (hface : f ≠ cut.face.face) :
    swapFaceEquiv P cut (oldFace P cut.swap f) =
      oldFace P cut f := by
  have hselected :
      f.castSucc ≠ cut.face.face.castSucc := by
    exact fun h =>
      hface (Fin.castSucc_injective _ h)
  have hlast :
      f.castSucc ≠ Fin.last P.faces.length :=
    Fin.castSucc_ne_last f
  simp [swapFaceEquiv, flipFaceIndexEquiv,
    oldFace, Equiv.swap_apply_of_ne_of_ne
      hselected hlast]
def swapRawEdgeRelabeling
    (P : FiniteCyclicPresentation) (_cut : P2Cut P) :
    EdgeRelabeling (Fin (P.edgeCount + 1))
      (Fin (P.edgeCount + 1)) where
  edgeEquiv := Equiv.refl _
  reverse := fun e ↦ decide (e = freshEdge P)
def swapEdgeRelabeling
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    EdgeRelabeling (split P cut.swap).Edge
      (split P cut).Edge := by
  change
    EdgeRelabeling (Fin (P.edgeCount + 1))
      (Fin (P.edgeCount + 1))
  exact swapRawEdgeRelabeling P cut
@[simp]
theorem swapEdgeRelabeling_pos_fresh
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    (swapRawEdgeRelabeling P cut).mapDart (.pos (freshEdge P)) =
      .neg (freshEdge P) := by
  simp [swapRawEdgeRelabeling, EdgeRelabeling.mapDart]
@[simp]
theorem swapEdgeRelabeling_neg_fresh
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    (swapRawEdgeRelabeling P cut).mapDart (.neg (freshEdge P)) =
      .pos (freshEdge P) := by
  simp [swapRawEdgeRelabeling, EdgeRelabeling.mapDart]
@[simp]
theorem swapEdgeRelabeling_castSucc
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (d : P.Dart) :
    (swapRawEdgeRelabeling P cut).mapDart (P1.castSuccDart d) =
      P1.castSuccDart d := by
  have hne :
      (edgeOfDart d).castSucc ≠ freshEdge P :=
    P1.firstSubedge_ne_freshEdge (edgeOfDart d)
  cases d with
  | pos e =>
      have he : e.castSucc ≠ freshEdge P := by
        simpa [edgeOfDart] using hne
      simp [swapRawEdgeRelabeling, EdgeRelabeling.mapDart, he]
  | neg e =>
      have he : e.castSucc ≠ freshEdge P := by
        simpa [edgeOfDart] using hne
      simp [swapRawEdgeRelabeling, EdgeRelabeling.mapDart, he]
@[simp]
theorem map_swapEdgeRelabeling_retainWord
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (word : List P.Dart) :
    (retainWord word).map (swapRawEdgeRelabeling P cut).mapDart =
      retainWord word := by
  change
    (word.map P1.castSuccDart).map
        (swapRawEdgeRelabeling P cut).mapDart =
      word.map P1.castSuccDart
  rw [List.map_map]
  apply List.map_congr_left
  intro d _hd
  exact swapEdgeRelabeling_castSucc P cut d
theorem map_swap_selectedBoundary
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    (selectedBoundary P cut.swap).map
        (swapRawEdgeRelabeling P cut).mapDart |>.IsRotated
      (rightBoundary P cut) := by
  cases h : cut.face.orientation
  · rw [selectedBoundary_of_orientation_false P cut.swap (by simpa using h),
      rightBoundary_of_orientation_false P cut h]
    simp only [List.map_append, List.map_singleton,
      swapEdgeRelabeling_pos_fresh,
      map_swapEdgeRelabeling_retainWord, P2Cut.swap]
    exact
      (List.isRotated_append
        (l := retainWord cut.right)
        (l' := [SignedDart.neg (freshEdge P)]))
  · rw [selectedBoundary_of_orientation_true P cut.swap (by simpa using h),
      rightBoundary_of_orientation_true P cut h]
    simp only [List.map_cons, swapEdgeRelabeling_neg_fresh,
      ← EdgeRelabeling.inverseWord_map_mapDart,
      map_swapEdgeRelabeling_retainWord, P2Cut.swap]
    exact
      (List.isRotated_append
        (l := [SignedDart.pos (freshEdge P)])
        (l' := inverseWord (retainWord cut.right)))
theorem map_swap_rightBoundary
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    (rightBoundary P cut.swap).map
        (swapRawEdgeRelabeling P cut).mapDart |>.IsRotated
      (selectedBoundary P cut) := by
  cases h : cut.face.orientation
  · rw [rightBoundary_of_orientation_false P cut.swap (by simpa using h),
      selectedBoundary_of_orientation_false P cut h]
    simp only [List.map_cons, swapEdgeRelabeling_neg_fresh,
      map_swapEdgeRelabeling_retainWord, P2Cut.swap]
    exact
      (List.isRotated_append
        (l := [SignedDart.pos (freshEdge P)])
        (l' := retainWord cut.left))
  · rw [rightBoundary_of_orientation_true P cut.swap (by simpa using h),
      selectedBoundary_of_orientation_true P cut h]
    simp only [List.map_append, List.map_singleton,
      swapEdgeRelabeling_pos_fresh,
      ← EdgeRelabeling.inverseWord_map_mapDart,
      map_swapEdgeRelabeling_retainWord, P2Cut.swap]
    exact
      (List.isRotated_append
        (l := inverseWord (retainWord cut.left))
        (l' := [SignedDart.neg (freshEdge P)]))
theorem map_boundary_swap_old_selected
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    (((split P cut.swap).boundary
        (oldFace P cut.swap cut.face.face)).map
          (swapEdgeRelabeling P cut).mapDart).IsRotated
      ((split P cut).boundary (rightFace P cut)) := by
  have hface : cut.face.face = cut.swap.face.face := by
    rfl
  rw [hface, split_boundary_selected, split_boundary_right]
  change
    ((selectedBoundary P cut.swap).map
      (swapRawEdgeRelabeling P cut).mapDart).IsRotated
        (rightBoundary P cut)
  exact map_swap_selectedBoundary P cut
theorem map_boundary_swap_right
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    (((split P cut.swap).boundary
        (rightFace P cut.swap)).map
          (swapEdgeRelabeling P cut).mapDart).IsRotated
      ((split P cut).boundary
        (oldFace P cut cut.face.face)) := by
  rw [split_boundary_right, split_boundary_selected]
  change
    ((rightBoundary P cut.swap).map
      (swapRawEdgeRelabeling P cut).mapDart).IsRotated
        (selectedBoundary P cut)
  exact map_swap_rightBoundary P cut
theorem map_boundary_swap_old_of_ne
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    {f : P.Face} (hface : f ≠ cut.face.face) :
    ((split P cut.swap).boundary
        (oldFace P cut.swap f)).map
          (swapEdgeRelabeling P cut).mapDart =
      (split P cut).boundary (oldFace P cut f) := by
  have hfaceSwap : f ≠ cut.swap.face.face := by
    simpa using hface
  calc
    ((split P cut.swap).boundary
        (oldFace P cut.swap f)).map
          (swapEdgeRelabeling P cut).mapDart =
        (retainWord (P.boundary f)).map
          (swapEdgeRelabeling P cut).mapDart :=
      congrArg
        (List.map (swapEdgeRelabeling P cut).mapDart)
        (split_boundary_old_of_ne P cut.swap hfaceSwap)
    _ = (show List (split P cut).Dart from
        retainWord (P.boundary f)) :=
      by
        change
          (retainWord (P.boundary f)).map
              (swapRawEdgeRelabeling P cut).mapDart =
            retainWord (P.boundary f)
        exact map_swapEdgeRelabeling_retainWord P cut _
    _ = (split P cut).boundary (oldFace P cut f) :=
      (split_boundary_old_of_ne P cut hface).symm
def swapSignedPresentationIso
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    SignedPresentationIso (split P cut.swap) (split P cut) where
  edgeRelabeling := swapEdgeRelabeling P cut
  faceEquiv := swapFaceEquiv P cut
  boundary_rotated := by
    intro q
    rcases face_cases P cut.swap q with ⟨f, rfl⟩ | rfl
    · by_cases hface : f = cut.face.face
      · subst f
        simpa only [swapFaceEquiv_old_selected] using
          map_boundary_swap_old_selected P cut
      · rw [map_boundary_swap_old_of_ne P cut hface,
          swapFaceEquiv_old_of_ne P cut hface,
          split_boundary_old_of_ne P cut hface] <;> exact List.IsRotated.refl _
    · simpa only [swapFaceEquiv_right] using
        map_boundary_swap_right P cut
def flipEdgeRelabeling
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    EdgeRelabeling (split P cut.flip).Edge (split P cut).Edge := by
  change
    EdgeRelabeling (Fin (P.edgeCount + 1))
      (Fin (P.edgeCount + 1))
  exact EdgeRelabeling.refl _
@[simp]
theorem flipEdgeRelabeling_mapDart
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (d : (split P cut.flip).Dart) :
    (flipEdgeRelabeling P cut).mapDart d = d := by
  cases d <;> rfl
@[simp]
theorem map_flipEdgeRelabeling
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (word : List (split P cut.flip).Dart) :
    word.map (flipEdgeRelabeling P cut).mapDart = word := by
  induction word with
  | nil => rfl
  | cons d word ih =>
      rw [List.map_cons,
        flipEdgeRelabeling_mapDart]
      exact congrArg (List.cons d) ih
theorem map_boundary_flip_old_selected
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    ((split P cut.flip).boundary
        (oldFace P cut.flip cut.face.face)).map
          (flipEdgeRelabeling P cut).mapDart =
      (split P cut).boundary (rightFace P cut) := by
  calc
    ((split P cut.flip).boundary
        (oldFace P cut.flip cut.face.face)).map
          (flipEdgeRelabeling P cut).mapDart =
        (selectedBoundary P cut.flip).map
          (flipEdgeRelabeling P cut).mapDart :=
      congrArg
        (List.map (flipEdgeRelabeling P cut).mapDart)
        (split_boundary_selected P cut.flip)
    _ = (show List (split P cut).Dart from
        selectedBoundary P cut.flip) :=
      map_flipEdgeRelabeling P cut _
    _ = (show List (split P cut).Dart from
        rightBoundary P cut) :=
      selectedBoundary_flip P cut
    _ = (split P cut).boundary (rightFace P cut) :=
      (split_boundary_right P cut).symm
theorem map_boundary_flip_right
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    ((split P cut.flip).boundary
        (rightFace P cut.flip)).map
          (flipEdgeRelabeling P cut).mapDart =
      (split P cut).boundary
        (oldFace P cut cut.face.face) := by
  calc
    ((split P cut.flip).boundary
        (rightFace P cut.flip)).map
          (flipEdgeRelabeling P cut).mapDart =
        (rightBoundary P cut.flip).map
          (flipEdgeRelabeling P cut).mapDart :=
      congrArg
        (List.map (flipEdgeRelabeling P cut).mapDart)
        (split_boundary_right P cut.flip)
    _ = (show List (split P cut).Dart from
        rightBoundary P cut.flip) :=
      map_flipEdgeRelabeling P cut _
    _ = (show List (split P cut).Dart from
        selectedBoundary P cut) :=
      rightBoundary_flip P cut
    _ = (split P cut).boundary
        (oldFace P cut cut.face.face) :=
      (split_boundary_selected P cut).symm
theorem map_boundary_flip_old_of_ne
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    {f : P.Face} (hface : f ≠ cut.face.face) :
    ((split P cut.flip).boundary
        (oldFace P cut.flip f)).map
          (flipEdgeRelabeling P cut).mapDart =
      (split P cut).boundary (oldFace P cut f) := by
  have hfaceFlip : f ≠ cut.flip.face.face := by
    simpa using hface
  calc
    ((split P cut.flip).boundary
        (oldFace P cut.flip f)).map
          (flipEdgeRelabeling P cut).mapDart =
        (retainWord (P.boundary f)).map
          (flipEdgeRelabeling P cut).mapDart :=
      congrArg
        (List.map (flipEdgeRelabeling P cut).mapDart)
        (split_boundary_old_of_ne
          P cut.flip hfaceFlip)
    _ = (show List (split P cut).Dart from
        retainWord (P.boundary f)) :=
      map_flipEdgeRelabeling P cut _
    _ = (split P cut).boundary (oldFace P cut f) :=
      (split_boundary_old_of_ne P cut hface).symm
def flipSignedPresentationIso
    (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    SignedPresentationIso (split P cut.flip) (split P cut) where
  edgeRelabeling := flipEdgeRelabeling P cut
  faceEquiv := flipFaceEquiv P cut
  boundary_rotated := by
    intro q
    rcases face_cases P cut.flip q with ⟨f, rfl⟩ | rfl
    · by_cases hface : f = cut.face.face
      · subst f
        rw [map_boundary_flip_old_selected,
          flipFaceEquiv_old_selected,
          split_boundary_right] <;> exact List.IsRotated.refl _
      · rw [map_boundary_flip_old_of_ne P cut hface,
          flipFaceEquiv_old_of_ne P cut hface,
          split_boundary_old_of_ne P cut hface] <;> exact List.IsRotated.refl _
    · rw [map_boundary_flip_right,
        flipFaceEquiv_right,
        split_boundary_selected] <;> exact List.IsRotated.refl _
end P2
end FiniteCyclicPresentation
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ClassificationOfSurfaces.P2DegenerateDisk -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
namespace P2DegenerateDisk
theorem norm_le_one {n : ℕ} (z : PolygonCell n) :
    ‖z.val‖ ≤ 1 := by
  simpa [Metric.mem_closedBall, dist_zero_right] using z.property
def teardropMap {n : ℕ} (z : PolygonCell n) : ℂ :=
  (1 - z.val) ^ 2
theorem continuous_teardropMap {n : ℕ} :
    Continuous (teardropMap : PolygonCell n → ℂ) := by
  unfold teardropMap
  fun_prop
theorem eq_one_of_re_eq_one {n : ℕ} (z : PolygonCell n)
    (hre : z.val.re = 1) :
    z.val = 1 := by
  have hnorm : Complex.normSq z.val ≤ 1 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_le_one z, norm_nonneg z.val]
  apply Complex.ext
  · simpa using hre
  · simp only [Complex.one_im]
    rw [Complex.normSq_apply] at hnorm
    nlinarith
theorem teardropMap_injective {n m : ℕ}
    {z : PolygonCell n} {w : PolygonCell m}
    (h : teardropMap z = teardropMap w) :
    z.val = w.val := by
  let u : ℂ := 1 - z.val
  let v : ℂ := 1 - w.val
  have hprod : (u - v) * (u + v) = 0 := by
    calc
      (u - v) * (u + v) = u ^ 2 - v ^ 2 := by ring
      _ = 0 := by
        dsimp [u, v, teardropMap] at h ⊢
        rw [h]
        ring
  rcases mul_eq_zero.mp hprod with huv | huv
  · dsimp [u, v] at huv
    linear_combination -huv
  · have hsum : z.val + w.val = 2 := by
      dsimp [u, v] at huv
      calc
        z.val + w.val =
            2 - ((1 - z.val) + (1 - w.val)) := by ring
        _ = 2 := by rw [huv, sub_zero]
    have hzre : z.val.re ≤ 1 :=
      (Complex.re_le_norm z.val).trans (norm_le_one z)
    have hwre : w.val.re ≤ 1 :=
      (Complex.re_le_norm w.val).trans (norm_le_one w)
    have hsumre := congrArg Complex.re hsum
    change z.val.re + w.val.re = 2 at hsumre
    have hzre_eq : z.val.re = 1 := by linarith
    have hwre_eq : w.val.re = 1 := by linarith
    rw [eq_one_of_re_eq_one z hzre_eq,
      eq_one_of_re_eq_one w hwre_eq]
abbrev Teardrop :=
  Set.range (teardropMap : PolygonCell 1 → ℂ)
def toTeardrop (z : PolygonCell 1) : Teardrop :=
  ⟨teardropMap z, ⟨z, rfl⟩⟩
theorem continuous_toTeardrop :
    Continuous toTeardrop := by
  exact continuous_induced_rng.2 continuous_teardropMap
theorem toTeardrop_bijective :
    Function.Bijective toTeardrop := by
  constructor
  · intro z w h
    apply PolygonCell.ext
    exact teardropMap_injective (congrArg Subtype.val h)
  · rintro ⟨x, z, rfl⟩
    exact ⟨z, rfl⟩
noncomputable def teardropHomeomorph :
    PolygonCell 1 ≃ₜ Teardrop :=
  IsHomeomorph.homeomorph toTeardrop
    ((isHomeomorph_iff_continuous_bijective).2
      ⟨continuous_toTeardrop, toTeardrop_bijective⟩)
@[simp]
theorem teardropHomeomorph_apply_val (z : PolygonCell 1) :
    (teardropHomeomorph z).val = teardropMap z :=
  by
    simp [teardropHomeomorph, toTeardrop]
theorem one_sub_smul_mem_closedBall
    (z : PolygonCell 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖(1 : ℂ) - s * (1 - z.val)‖ ≤ 1 := by
  have hconvex :
      (1 : ℂ) - s * (1 - z.val) =
        (1 - (s : ℂ)) * (1 : ℂ) + (s : ℂ) * z.val := by
    ring
  rw [hconvex]
  calc
    ‖(1 - (s : ℂ)) * (1 : ℂ) + (s : ℂ) * z.val‖ ≤
        ‖(1 - (s : ℂ)) * (1 : ℂ)‖ +
          ‖(s : ℂ) * z.val‖ :=
      norm_add_le _ _
    _ = (1 - s) + s * ‖z.val‖ := by
      rw [norm_mul, norm_mul, norm_one, mul_one]
      have hsub :
          (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) := by
        norm_num
      rw [hsub, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hs0, abs_of_nonneg (sub_nonneg.mpr hs1)]
    _ ≤ 1 := by
      have hz := norm_le_one z
      nlinarith
theorem smul_teardropMap_mem_range
    (z : PolygonCell 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (s : ℂ) * teardropMap z ∈
      Set.range (teardropMap : PolygonCell 1 → ℂ) := by
  let r : ℝ := Real.sqrt s
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := by
    simpa [r] using hs1
  let w : PolygonCell 1 :=
    ⟨(1 : ℂ) - r * (1 - z.val), by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        one_sub_smul_mem_closedBall z hr0 hr1⟩
  refine ⟨w, ?_⟩
  unfold teardropMap
  dsimp [w, r]
  have hsqrt : (Real.sqrt s) ^ 2 = s :=
    Real.sq_sqrt hs0
  have hsqrtC : (Real.sqrt s : ℂ) ^ 2 = (s : ℂ) := by
    exact_mod_cast hsqrt
  rw [show (1 : ℂ) -
      ((1 : ℂ) - (Real.sqrt s : ℂ) * (1 - z.val)) =
        (Real.sqrt s : ℂ) * (1 - z.val) by ring]
  rw [mul_pow, hsqrtC]
noncomputable def monogonMap (z : PolygonCell 1) : ℂ :=
  (((2 : ℝ)⁻¹ : ℝ) : ℂ) * teardropMap z
theorem continuous_monogonMap :
    Continuous monogonMap := by
  unfold monogonMap
  exact continuous_const.mul continuous_teardropMap
theorem monogonMap_mem_teardrop (z : PolygonCell 1) :
    monogonMap z ∈ Set.range
      (teardropMap : PolygonCell 1 → ℂ) := by
  unfold monogonMap
  exact smul_teardropMap_mem_range
    (s := (2 : ℝ)⁻¹) z (by norm_num) (by norm_num)
noncomputable def chordHeight (z : PolygonCell 2) : ℝ :=
  Real.sqrt (1 - z.val.re ^ 2)
theorem re_sq_le_one (z : PolygonCell 2) :
    z.val.re ^ 2 ≤ 1 := by
  have hnormSq : Complex.normSq z.val ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_le_one z, norm_nonneg z.val]
  rw [Complex.normSq_apply] at hnormSq
  nlinarith [sq_nonneg z.val.im]
theorem chordHeight_nonneg (z : PolygonCell 2) :
    0 ≤ chordHeight z :=
  Real.sqrt_nonneg _
theorem chordHeight_sq (z : PolygonCell 2) :
    chordHeight z ^ 2 = 1 - z.val.re ^ 2 := by
  exact Real.sq_sqrt (sub_nonneg.mpr (re_sq_le_one z))
theorem neg_chordHeight_le_im (z : PolygonCell 2) :
    -chordHeight z ≤ z.val.im := by
  have hnormSq : Complex.normSq z.val ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_le_one z, norm_nonneg z.val]
  rw [Complex.normSq_apply] at hnormSq
  have hs := chordHeight_sq z
  have hs0 := chordHeight_nonneg z
  nlinarith [sq_nonneg (z.val.im + chordHeight z)]
theorem im_le_chordHeight (z : PolygonCell 2) :
    z.val.im ≤ chordHeight z := by
  have hnormSq : Complex.normSq z.val ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_le_one z, norm_nonneg z.val]
  rw [Complex.normSq_apply] at hnormSq
  have hs := chordHeight_sq z
  have hs0 := chordHeight_nonneg z
  nlinarith [sq_nonneg (z.val.im - chordHeight z)]
noncomputable def collarCircleValue (z : PolygonCell 2) : ℂ :=
  ((z.val.re : ℂ) - (chordHeight z : ℂ) * Complex.I) ^ 2
theorem collarCircleValue_norm (z : PolygonCell 2) :
    ‖collarCircleValue z‖ = 1 := by
  let a : ℂ :=
    (z.val.re : ℂ) - (chordHeight z : ℂ) * Complex.I
  have haSq : Complex.normSq a = 1 := by
    rw [Complex.normSq_apply]
    simp only [a, Complex.sub_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      mul_zero, sub_zero, Complex.sub_im,
      Complex.mul_im, Complex.I_im, mul_one, add_zero,
      zero_sub]
    nlinarith [chordHeight_sq z]
  have haNorm : ‖a‖ = 1 := by
    have hnorm0 := norm_nonneg a
    rw [Complex.normSq_eq_norm_sq] at haSq
    nlinarith
  change ‖a ^ 2‖ = 1
  rw [norm_pow, haNorm]
  norm_num
noncomputable def collarCirclePoint (z : PolygonCell 2) :
    PolygonCell 1 :=
  ⟨collarCircleValue z, by
    simp [Metric.mem_closedBall, dist_zero_right,
      collarCircleValue_norm z]⟩
theorem continuous_chordHeight :
    Continuous chordHeight := by
  unfold chordHeight
  fun_prop
theorem continuous_collarCircleValue :
    Continuous collarCircleValue := by
  unfold collarCircleValue
  apply Continuous.pow
  apply Continuous.sub
  · exact Complex.continuous_ofReal.comp
      (Complex.continuous_re.comp PolygonCell.continuous_val)
  · exact
      (Complex.continuous_ofReal.comp continuous_chordHeight).mul
        continuous_const
theorem teardropMap_collarCirclePoint
    (z : PolygonCell 2) :
    teardropMap (collarCirclePoint z) =
      (-4 : ℂ) * (chordHeight z : ℂ) ^ 2 *
        collarCircleValue z := by
  let x : ℝ := z.val.re
  let s : ℝ := chordHeight z
  let a : ℂ := (x : ℂ) - (s : ℂ) * Complex.I
  have hcircleR : x ^ 2 + s ^ 2 = 1 := by
    dsimp [x, s]
    nlinarith [chordHeight_sq z]
  have hcircleC : (x : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by
    exact_mod_cast hcircleR
  have hone : (1 : ℂ) - a ^ 2 =
      2 * Complex.I * (s : ℂ) * a := by
    apply Complex.ext
    · simp [a, pow_two]
      nlinarith [hcircleR]
    · simp [a, pow_two]
      ring
  have hI : (2 * Complex.I : ℂ) ^ 2 = -4 := by
    calc
      (2 * Complex.I : ℂ) ^ 2 =
          4 * (Complex.I * Complex.I) := by ring
      _ = -4 := by rw [Complex.I_mul_I]; ring
  change (1 - a ^ 2) ^ 2 =
    (-4 : ℂ) * (s : ℂ) ^ 2 * a ^ 2
  rw [hone]
  calc
    (2 * Complex.I * (s : ℂ) * a) ^ 2 =
        (2 * Complex.I) ^ 2 * (s : ℂ) ^ 2 * a ^ 2 := by ring
    _ = (-4 : ℂ) * (s : ℂ) ^ 2 * a ^ 2 := by rw [hI]
noncomputable def collarMap (z : PolygonCell 2) : ℂ :=
  let s := chordHeight z
  collarCircleValue z *
    ((s * z.val.im - 3 * s ^ 2 : ℝ) : ℂ)
theorem continuous_collarMap :
    Continuous collarMap := by
  unfold collarMap
  apply continuous_collarCircleValue.mul
  apply Complex.continuous_ofReal.comp
  exact
    (continuous_chordHeight.mul
      (Complex.continuous_im.comp PolygonCell.continuous_val)).sub
        (continuous_const.mul (continuous_chordHeight.pow 2))
theorem collarMap_eq_smul_teardropMap
    (z : PolygonCell 2) (hs : chordHeight z ≠ 0) :
    collarMap z =
      (((3 * chordHeight z ^ 2 -
          chordHeight z * z.val.im) /
            (4 * chordHeight z ^ 2) : ℝ) : ℂ) *
        teardropMap (collarCirclePoint z) := by
  let s : ℝ := chordHeight z
  let y : ℝ := z.val.im
  have hscalar :
      s * y - 3 * s ^ 2 =
        ((3 * s ^ 2 - s * y) / (4 * s ^ 2)) *
          (-4) * s ^ 2 := by
    have hs' : s ≠ 0 := by simpa [s] using hs
    field_simp [hs']
    ring
  have hscalarC :
      ((s * y - 3 * s ^ 2 : ℝ) : ℂ) =
        (((3 * s ^ 2 - s * y) / (4 * s ^ 2) : ℝ) : ℂ) *
          (-4 : ℂ) * (s : ℂ) ^ 2 := by
    exact_mod_cast hscalar
  rw [teardropMap_collarCirclePoint]
  unfold collarMap
  change
    collarCircleValue z *
        ((s * y - 3 * s ^ 2 : ℝ) : ℂ) =
      (((3 * s ^ 2 - s * y) / (4 * s ^ 2) : ℝ) : ℂ) *
        ((-4 : ℂ) * (s : ℂ) ^ 2 * collarCircleValue z)
  rw [hscalarC]
  ring
theorem collarScale_nonneg
    (z : PolygonCell 2) (hs : chordHeight z ≠ 0) :
    0 ≤ (3 * chordHeight z ^ 2 -
        chordHeight z * z.val.im) /
          (4 * chordHeight z ^ 2) := by
  have hspos : 0 < chordHeight z :=
    (chordHeight_nonneg z).lt_of_ne' hs
  have hy := im_le_chordHeight z
  apply div_nonneg
  · nlinarith
  · positivity
theorem collarScale_le_one
    (z : PolygonCell 2) (hs : chordHeight z ≠ 0) :
    (3 * chordHeight z ^ 2 -
        chordHeight z * z.val.im) /
          (4 * chordHeight z ^ 2) ≤ 1 := by
  have hspos : 0 < chordHeight z :=
    (chordHeight_nonneg z).lt_of_ne' hs
  have hy := neg_chordHeight_le_im z
  rw [div_le_one (by positivity)]
  nlinarith
theorem collarMap_mem_teardrop (z : PolygonCell 2) :
    collarMap z ∈ Set.range
      (teardropMap : PolygonCell 1 → ℂ) := by
  by_cases hs : chordHeight z = 0
  · refine ⟨⟨1, by simp [Metric.mem_closedBall]⟩, ?_⟩
    simp [collarMap, hs, teardropMap]
  · rw [collarMap_eq_smul_teardropMap z hs]
    exact smul_teardropMap_mem_range
      (collarCirclePoint z)
      (collarScale_nonneg z hs)
      (collarScale_le_one z hs)
theorem collarMap_eq_monogonMap_collarCirclePoint_of_im_eq
    (z : PolygonCell 2) (hy : z.val.im = chordHeight z) :
    collarMap z = monogonMap (collarCirclePoint z) := by
  unfold collarMap monogonMap
  rw [teardropMap_collarCirclePoint]
  rw [hy]
  norm_num
  ring
theorem side_zero_digon_val (t : unitInterval) :
    (PolygonCell.side (0 : Fin 2) t : PolygonCell 2).val =
      (Circle.exp (Real.pi * (t : ℝ)) : ℂ) := by
  change
    (Circle.exp
        (PolygonCell.sideAngle (0 : Fin 2) t) : ℂ) =
      (Circle.exp (Real.pi * (t : ℝ)) : ℂ)
  congr 2
  unfold PolygonCell.sideAngle
  norm_num
  ring
theorem side_zero_digon_im (t : unitInterval) :
    (PolygonCell.side (0 : Fin 2) t : PolygonCell 2).val.im =
      Real.sin (Real.pi * (t : ℝ)) := by
  rw [side_zero_digon_val]
  exact Complex.exp_ofReal_mul_I_im _
theorem chordHeight_side_zero_digon (t : unitInterval) :
    chordHeight (PolygonCell.side (0 : Fin 2) t) =
      Real.sin (Real.pi * (t : ℝ)) := by
  let z : PolygonCell 2 := PolygonCell.side (0 : Fin 2) t
  let θ : ℝ := Real.pi * (t : ℝ)
  have hθ0 : 0 ≤ θ := mul_nonneg Real.pi_pos.le t.property.1
  have hθπ : θ ≤ Real.pi := by
    dsimp [θ]
    nlinarith [Real.pi_pos, t.property.2]
  have hsin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
  have hre : z.val.re = Real.cos θ := by
    dsimp [z, θ]
    rw [side_zero_digon_val]
    exact Complex.exp_ofReal_mul_I_re _
  have him : z.val.im = Real.sin θ := by
    simpa [z, θ] using side_zero_digon_im t
  have hs := chordHeight_sq z
  have htrig := Real.sin_sq_add_cos_sq θ
  rw [hre] at hs
  have hheight0 := chordHeight_nonneg z
  change chordHeight z = Real.sin θ
  nlinarith
theorem collarCirclePoint_side_zero_digon_symm (t : unitInterval) :
    collarCirclePoint
        (PolygonCell.side (0 : Fin 2) (unitInterval.symm t)) =
      PolygonCell.side (0 : Fin 1) t := by
  apply PolygonCell.ext
  let u : unitInterval := unitInterval.symm t
  let θ : ℝ := Real.pi * (u : ℝ)
  have hheight :
      chordHeight (PolygonCell.side (0 : Fin 2) u) =
        Real.sin θ := by
    simpa [θ] using chordHeight_side_zero_digon u
  have hre :
      (PolygonCell.side (0 : Fin 2) u : PolygonCell 2).val.re =
        Real.cos θ := by
    rw [side_zero_digon_val]
    exact Complex.exp_ofReal_mul_I_re _
  have ha :
      ((Real.cos θ : ℂ) -
          (Real.sin θ : ℂ) * Complex.I) =
        (Circle.exp (-θ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
        zero_mul, sub_zero, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, zero_mul,
        mul_one, add_zero, zero_sub, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  change collarCircleValue
      (PolygonCell.side (0 : Fin 2) u) =
    (PolygonCell.side (0 : Fin 1) t : PolygonCell 1).val
  unfold collarCircleValue
  rw [hheight, hre, ha]
  change ((Circle.exp (-θ) : ℂ) ^ 2) =
    (Circle.exp (PolygonCell.sideAngle (0 : Fin 1) t) : ℂ)
  rw [pow_two, ← Circle.coe_mul, ← Circle.exp_add]
  apply congrArg (fun z : Circle ↦ (z : ℂ))
  apply Circle.exp_eq_exp.mpr
  refine ⟨-1, ?_⟩
  dsimp [θ, u]
  simp only [PolygonCell.sideAngle, Fin.val_zero, Nat.cast_one,
    div_one, Int.cast_neg, Int.cast_one,
    neg_mul, one_mul]
  ring
theorem monogonMap_fresh_seam (t : unitInterval) :
    monogonMap (PolygonCell.side (0 : Fin 1) t) =
      collarMap
        (PolygonCell.side (0 : Fin 2) (unitInterval.symm t)) := by
  symm
  rw [collarMap_eq_monogonMap_collarCirclePoint_of_im_eq,
    collarCirclePoint_side_zero_digon_symm]
  rw [side_zero_digon_im]
  exact (chordHeight_side_zero_digon (unitInterval.symm t)).symm
abbrev BaseChildPair :=
  DiskSquare.ChildPair 0 1
noncomputable def baseChildPairMap : BaseChildPair → Teardrop
  | .inl z => ⟨monogonMap z, monogonMap_mem_teardrop z⟩
  | .inr z => ⟨collarMap z, collarMap_mem_teardrop z⟩
theorem continuous_baseChildPairMap :
    Continuous baseChildPairMap := by
  apply continuous_induced_rng.2
  convert continuous_monogonMap.sumElim continuous_collarMap using 1
  funext x
  cases x <;> rfl
@[simp]
theorem baseChildPairMap_inr (z : PolygonCell 2) :
    (baseChildPairMap (.inr z)).val = collarMap z :=
  rfl
theorem baseChildPairMap_eq_of_generator
    {x y : BaseChildPair}
    (hxy : DiskSquare.ParamChildSeamGenerator 0 1 x y) :
    baseChildPairMap x = baseChildPairMap y := by
  cases hxy with
  | glue t =>
      apply Subtype.ext
      exact monogonMap_fresh_seam t
theorem baseChildPairMap_respects
    {x y : BaseChildPair}
    (hxy :
      Relation.EqvGen
        (DiskSquare.ParamChildSeamGenerator 0 1) x y) :
    baseChildPairMap x = baseChildPairMap y := by
  induction hxy with
  | rel _ _ h => exact baseChildPairMap_eq_of_generator h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
noncomputable def baseChildGluingMap :
    C(DiskSquare.ParamChildGluing 0 1, Teardrop) where
  toFun :=
    Quotient.lift baseChildPairMap fun _ _ hxy ↦
      baseChildPairMap_respects hxy
  continuous_toFun :=
    continuous_baseChildPairMap.quotient_lift fun _ _ hxy ↦
      baseChildPairMap_respects hxy
@[simp]
theorem baseChildGluingMap_mk (x : BaseChildPair) :
    baseChildGluingMap
        (@Quotient.mk'' BaseChildPair
          (DiskSquare.paramChildSeamSetoid 0 1) x) =
      baseChildPairMap x :=
  rfl
noncomputable def collarRadius (z : PolygonCell 2) : ℝ :=
  3 * chordHeight z ^ 2 - chordHeight z * z.val.im
theorem two_mul_chordHeight_sq_le_collarRadius
    (z : PolygonCell 2) :
    2 * chordHeight z ^ 2 ≤ collarRadius z := by
  have hs0 := chordHeight_nonneg z
  have hy := im_le_chordHeight z
  unfold collarRadius
  nlinarith
theorem collarRadius_nonneg (z : PolygonCell 2) :
    0 ≤ collarRadius z :=
  (mul_nonneg (by norm_num) (sq_nonneg _)).trans
    (two_mul_chordHeight_sq_le_collarRadius z)
theorem collarRadius_pos (z : PolygonCell 2)
    (hs : chordHeight z ≠ 0) :
    0 < collarRadius z := by
  have hsSq : 0 < chordHeight z ^ 2 :=
    sq_pos_of_ne_zero hs
  exact (mul_pos (by norm_num) hsSq).trans_le
    (two_mul_chordHeight_sq_le_collarRadius z)
theorem collarMap_eq_neg_radius_mul (z : PolygonCell 2) :
    collarMap z =
      (-(collarRadius z) : ℂ) * collarCircleValue z := by
  unfold collarMap collarRadius
  push_cast
  ring
theorem norm_collarMap (z : PolygonCell 2) :
    ‖collarMap z‖ = collarRadius z := by
  rw [collarMap_eq_neg_radius_mul, norm_mul,
    collarCircleValue_norm]
  rw [mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (collarRadius_nonneg z)]
theorem collarCircleValue_eq_of_collarMap_eq
    (z w : PolygonCell 2)
    (hz : chordHeight z ≠ 0)
    (hzw : collarMap z = collarMap w) :
    collarCircleValue z = collarCircleValue w := by
  have hradius :
      collarRadius z = collarRadius w := by
    rw [← norm_collarMap z, ← norm_collarMap w, hzw]
  have hradius_ne : collarRadius z ≠ 0 :=
    (collarRadius_pos z hz).ne'
  have hradius_ne_w : collarRadius w ≠ 0 := by
    rwa [← hradius]
  rw [collarMap_eq_neg_radius_mul,
    collarMap_eq_neg_radius_mul, hradius] at hzw
  exact mul_left_cancel₀
    (show (-(collarRadius w) : ℂ) ≠ 0 by
      exact_mod_cast neg_ne_zero.mpr hradius_ne_w)
    hzw
noncomputable def lowerChordValue (z : PolygonCell 2) : ℂ :=
  (z.val.re : ℂ) - (chordHeight z : ℂ) * Complex.I
theorem collarCircleValue_eq_lowerChordValue_sq
    (z : PolygonCell 2) :
    collarCircleValue z = lowerChordValue z ^ 2 :=
  rfl
theorem lowerChordValue_im (z : PolygonCell 2) :
    (lowerChordValue z).im = -chordHeight z := by
  simp [lowerChordValue]
theorem lowerChordValue_re (z : PolygonCell 2) :
    (lowerChordValue z).re = z.val.re := by
  simp [lowerChordValue]
theorem lowerChordValue_eq_of_collarCircleValue_eq
    (z w : PolygonCell 2)
    (hz : chordHeight z ≠ 0)
    (hzw : collarCircleValue z = collarCircleValue w) :
    lowerChordValue z = lowerChordValue w := by
  rw [collarCircleValue_eq_lowerChordValue_sq,
    collarCircleValue_eq_lowerChordValue_sq] at hzw
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hzw with heq | hneg
  · exact heq
  · exfalso
    have him := congrArg Complex.im hneg
    rw [lowerChordValue_im, Complex.neg_im,
      lowerChordValue_im] at him
    have hzpos : 0 < chordHeight z :=
      (chordHeight_nonneg z).lt_of_ne' hz
    have hw0 := chordHeight_nonneg w
    linarith
theorem collarMap_injective_of_chordHeight_ne_zero
    (z w : PolygonCell 2)
    (hz : chordHeight z ≠ 0)
    (hzw : collarMap z = collarMap w) :
    z = w := by
  have hcircle :=
    collarCircleValue_eq_of_collarMap_eq z w hz hzw
  have hlower :=
    lowerChordValue_eq_of_collarCircleValue_eq z w hz hcircle
  have hre : z.val.re = w.val.re := by
    simpa only [lowerChordValue_re] using
      congrArg Complex.re hlower
  have hs : chordHeight z = chordHeight w := by
    have him := congrArg Complex.im hlower
    rw [lowerChordValue_im, lowerChordValue_im] at him
    linarith
  have hradius :
      collarRadius z = collarRadius w := by
    rw [← norm_collarMap z, ← norm_collarMap w, hzw]
  have him : z.val.im = w.val.im := by
    have hzpos : 0 < chordHeight z :=
      (chordHeight_nonneg z).lt_of_ne' hz
    unfold collarRadius at hradius
    rw [hs] at hradius
    nlinarith
  apply PolygonCell.ext
  exact Complex.ext hre him
theorem chordHeight_eq_zero_of_collarRadius_eq_zero
    (z : PolygonCell 2) (hradius : collarRadius z = 0) :
    chordHeight z = 0 := by
  have hle := two_mul_chordHeight_sq_le_collarRadius z
  rw [hradius] at hle
  have hs0 := chordHeight_nonneg z
  nlinarith [sq_nonneg (chordHeight z)]
theorem eq_side_zero_or_side_one_of_chordHeight_eq_zero
    (z : PolygonCell 2) (hs : chordHeight z = 0) :
    z = PolygonCell.side (0 : Fin 2) 0 ∨
      z = PolygonCell.side (0 : Fin 2) 1 := by
  have hsSq := chordHeight_sq z
  rw [hs] at hsSq
  have hreSq : z.val.re ^ 2 = 1 := by
    nlinarith
  have hnormSq : Complex.normSq z.val ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_le_one z, norm_nonneg z.val]
  rw [Complex.normSq_apply] at hnormSq
  have him : z.val.im = 0 := by
    nlinarith [sq_nonneg z.val.im]
  rcases sq_eq_one_iff.mp hreSq with hre | hre
  · left
    apply PolygonCell.ext
    rw [side_zero_digon_val]
    apply Complex.ext
    · simpa using hre
    · simpa using him
  · right
    apply PolygonCell.ext
    rw [side_zero_digon_val]
    apply Complex.ext
    · simpa [Circle.coe_exp] using hre
    · simpa [Circle.coe_exp] using him
theorem inr_tip_eqv_inl_monogon_basepoint
    (z : PolygonCell 2) (hs : chordHeight z = 0) :
    Relation.EqvGen
        (DiskSquare.ParamChildSeamGenerator 0 1)
        (.inr z : BaseChildPair)
        (.inl (PolygonCell.side (0 : Fin 1) 0)) := by
  rcases eq_side_zero_or_side_one_of_chordHeight_eq_zero z hs with hz | hz
  · subst z
    have hgen :=
      Relation.EqvGen.rel _ _
        (DiskSquare.ParamChildSeamGenerator.glue
          (l := 0) (r := 1) (1 : unitInterval))
    exact Relation.EqvGen.symm _ _ (by
      simpa [PolygonCell.side_zero_eq_side_one_monogon] using hgen)
  · subst z
    have hgen :=
      Relation.EqvGen.rel _ _
        (DiskSquare.ParamChildSeamGenerator.glue
          (l := 0) (r := 1) (0 : unitInterval))
    exact Relation.EqvGen.symm _ _ (by simpa using hgen)
theorem baseChildPair_eqvGen_inr_inr_of_map_eq
    (z w : PolygonCell 2) (hzw : collarMap z = collarMap w) :
    Relation.EqvGen
        (DiskSquare.ParamChildSeamGenerator 0 1)
        (.inr z : BaseChildPair) (.inr w) := by
  by_cases hz : chordHeight z = 0
  · have hzmap : collarMap z = 0 := by
      simp [collarMap, hz]
    have hwmap : collarMap w = 0 := hzmap ▸ hzw.symm
    have hradius : collarRadius w = 0 := by
      rw [← norm_collarMap w, hwmap, norm_zero]
    have hw := chordHeight_eq_zero_of_collarRadius_eq_zero w hradius
    exact Relation.EqvGen.trans _ _ _
      (inr_tip_eqv_inl_monogon_basepoint z hz)
      (Relation.EqvGen.symm _ _
        (inr_tip_eqv_inl_monogon_basepoint w hw))
  · have heq :=
      collarMap_injective_of_chordHeight_ne_zero z w hz hzw
    subst w
    exact Relation.EqvGen.refl _
theorem exists_side_zero_digon_eq_of_im_eq_chordHeight
    (z : PolygonCell 2) (hy : z.val.im = chordHeight z) :
    ∃ t : unitInterval, PolygonCell.side (0 : Fin 2) t = z := by
  have hcircleSq :
      z.val.re ^ 2 + z.val.im ^ 2 = 1 := by
    rw [hy, chordHeight_sq]
    ring
  have hnorm : ‖z.val‖ = 1 := by
    have hnormSq : ‖z.val‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      simpa [pow_two] using hcircleSq
    nlinarith [norm_nonneg z.val]
  let q : Circle :=
    ⟨z.val, mem_sphere_zero_iff_norm.mpr hnorm⟩
  have harg0 : 0 ≤ q.val.arg := by
    rw [Complex.arg_nonneg_iff]
    exact hy.trans_ge (chordHeight_nonneg z)
  have hargPi : q.val.arg ≤ Real.pi :=
    Complex.arg_le_pi _
  let t : unitInterval :=
    ⟨q.val.arg / Real.pi,
      div_nonneg harg0 Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 hargPi⟩
  refine ⟨t, ?_⟩
  apply PolygonCell.ext
  rw [side_zero_digon_val]
  have hangle :
      Real.pi * (t : ℝ) = q.val.arg := by
    dsimp [t]
    field_simp [Real.pi_ne_zero]
  rw [hangle]
  exact congrArg Subtype.val (Circle.exp_arg q)
theorem teardrop_radial_scale_le_one
    (z q : PolygonCell 1) (hqnorm : ‖q.val‖ = 1)
    (hqcusp : q.val ≠ 1) {μ : ℝ} (hμ : 1 ≤ μ)
    (hscale :
      teardropMap z = (μ : ℂ) * teardropMap q) :
    μ ≤ 1 := by
  let u : ℂ := 1 - z.val
  let v : ℂ := 1 - q.val
  let r : ℝ := Real.sqrt μ
  have hμ0 : 0 ≤ μ := le_trans (by norm_num) hμ
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrSq : r ^ 2 = μ := by
    exact Real.sq_sqrt hμ0
  have hr1 : 1 ≤ r := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hμ
  have hsq :
      u ^ 2 = ((r : ℂ) * v) ^ 2 := by
    dsimp [u, v, r, teardropMap] at hscale ⊢
    rw [mul_pow]
    have hrSqC : (Real.sqrt μ : ℂ) ^ 2 = (μ : ℂ) := by
      exact_mod_cast hrSq
    rw [hrSqC]
    exact hscale
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with hplus | hminus
  · have hzval :
        z.val = 1 - (r : ℂ) * (1 - q.val) := by
      dsimp [u, v] at hplus
      linear_combination -hplus
    have hqre : q.val.re < 1 := by
      have hle :
          q.val.re ≤ 1 :=
        (Complex.re_le_norm q.val).trans_eq hqnorm
      exact lt_of_le_of_ne hle fun heq ↦
        hqcusp (eq_one_of_re_eq_one q heq)
    have hqSq : q.val.re ^ 2 + q.val.im ^ 2 = 1 := by
      have h := congrArg (fun x : ℝ ↦ x ^ 2) hqnorm
      rw [← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply] at h
      simpa [pow_two] using h
    have hformula :
        Complex.normSq
            (1 - (r : ℂ) * (1 - q.val)) =
          1 + 2 * r * (r - 1) * (1 - q.val.re) := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re,
        Complex.re_ofReal_mul, Complex.sub_im,
        Complex.one_im, Complex.im_ofReal_mul, zero_sub]
      linear_combination r ^ 2 * hqSq
    have hnormz : Complex.normSq z.val ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_le_one z, norm_nonneg z.val]
    rw [hzval, hformula] at hnormz
    have hrle : r ≤ 1 := by
      by_contra hr
      have hrlt : 1 < r := lt_of_not_ge hr
      have hprod :
          0 < 2 * r * (r - 1) * (1 - q.val.re) := by
        positivity
      linarith
    nlinarith [hrSq]
  · have hzval :
        z.val = 1 + (r : ℂ) * (1 - q.val) := by
      dsimp [u, v] at hminus
      linear_combination -hminus
    have hqre : q.val.re < 1 := by
      have hle :
          q.val.re ≤ 1 :=
        (Complex.re_le_norm q.val).trans_eq hqnorm
      exact lt_of_le_of_ne hle fun heq ↦
        hqcusp (eq_one_of_re_eq_one q heq)
    have hqSq : q.val.re ^ 2 + q.val.im ^ 2 = 1 := by
      have h := congrArg (fun x : ℝ ↦ x ^ 2) hqnorm
      rw [← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply] at h
      simpa [pow_two] using h
    have hformula :
        Complex.normSq
            (1 + (r : ℂ) * (1 - q.val)) =
          1 + 2 * r * (r + 1) * (1 - q.val.re) := by
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re,
        Complex.re_ofReal_mul, Complex.sub_re,
        Complex.add_im, Complex.one_im,
        Complex.im_ofReal_mul, Complex.sub_im, zero_sub]
      linear_combination r ^ 2 * hqSq
    have hnormz : Complex.normSq z.val ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_le_one z, norm_nonneg z.val]
    rw [hzval, hformula] at hnormz
    have hprod :
        0 < 2 * r * (r + 1) * (1 - q.val.re) := by
      have hrpos : 0 < r := lt_of_lt_of_le (by norm_num) hr1
      positivity
    linarith
theorem collarScale_half_le
    (z : PolygonCell 2) (hs : chordHeight z ≠ 0) :
    (2 : ℝ)⁻¹ ≤
      (3 * chordHeight z ^ 2 -
          chordHeight z * z.val.im) /
        (4 * chordHeight z ^ 2) := by
  have hspos : 0 < chordHeight z :=
    (chordHeight_nonneg z).lt_of_ne' hs
  have hy := im_le_chordHeight z
  rw [le_div_iff₀ (by positivity)]
  norm_num
  nlinarith
theorem norm_collarCirclePoint (z : PolygonCell 2) :
    ‖(collarCirclePoint z).val‖ = 1 :=
  collarCircleValue_norm z
theorem collarCirclePoint_ne_cusp
    (z : PolygonCell 2) (hs : chordHeight z ≠ 0) :
    (collarCirclePoint z).val ≠ 1 := by
  intro hcusp
  have htd := teardropMap_collarCirclePoint z
  have hleftzero :
      teardropMap (collarCirclePoint z) = 0 := by
    unfold teardropMap
    rw [hcusp]
    ring
  have hzero' :
      (-4 : ℂ) * (chordHeight z : ℂ) ^ 2 *
          collarCircleValue z = 0 :=
    htd.symm.trans hleftzero
  have hzero :
      (-4 : ℂ) * (chordHeight z : ℂ) ^ 2 = 0 := by
    rw [show collarCircleValue z = 1 from hcusp,
      mul_one] at hzero'
    exact hzero'
  rcases mul_eq_zero.mp hzero with hfour | hsSq
  · norm_num at hfour
  · exact hs (by
      exact_mod_cast (sq_eq_zero_iff.mp hsSq))
theorem eq_monogon_basepoint_of_monogonMap_eq_zero
    (z : PolygonCell 1) (hz : monogonMap z = 0) :
    z = PolygonCell.side (0 : Fin 1) 0 := by
  have htd : teardropMap z = 0 := by
    unfold monogonMap at hz
    have hhalf :
        ((((2 : ℝ)⁻¹ : ℝ) : ℂ)) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp hz).resolve_left hhalf
  apply PolygonCell.ext
  apply teardropMap_injective
  rw [htd]
  change 0 =
    (1 -
      (Circle.exp
        (PolygonCell.sideAngle (0 : Fin 1) 0) : ℂ)) ^ 2
  simp [PolygonCell.sideAngle]
theorem baseChildPair_eqvGen_inl_inr_of_map_eq
    (z : PolygonCell 1) (w : PolygonCell 2)
    (hzw : monogonMap z = collarMap w) :
    Relation.EqvGen
        (DiskSquare.ParamChildSeamGenerator 0 1)
        (.inl z : BaseChildPair) (.inr w) := by
  by_cases hs : chordHeight w = 0
  · have hwmap : collarMap w = 0 := by
      simp [collarMap, hs]
    have hzmap : monogonMap z = 0 := hzw.trans hwmap
    have hz := eq_monogon_basepoint_of_monogonMap_eq_zero z hzmap
    subst z
    exact Relation.EqvGen.symm _ _
      (inr_tip_eqv_inl_monogon_basepoint w hs)
  · let scale : ℝ :=
      (3 * chordHeight w ^ 2 -
          chordHeight w * w.val.im) /
        (4 * chordHeight w ^ 2)
    have hcollar :
        collarMap w =
          (scale : ℂ) * teardropMap (collarCirclePoint w) := by
      simpa [scale] using collarMap_eq_smul_teardropMap w hs
    have hscale :
        teardropMap z =
          ((2 * scale : ℝ) : ℂ) *
            teardropMap (collarCirclePoint w) := by
      unfold monogonMap at hzw
      rw [hcollar] at hzw
      calc
        teardropMap z =
            (2 : ℂ) *
              (((((2 : ℝ)⁻¹ : ℝ) : ℂ)) *
                teardropMap z) := by
                  norm_num
                  ring
        _ = (2 : ℂ) *
              ((scale : ℂ) *
                teardropMap (collarCirclePoint w)) := by
              rw [hzw]
        _ = ((2 * scale : ℝ) : ℂ) *
              teardropMap (collarCirclePoint w) := by
              push_cast
              ring
    have hμone :
        2 * scale ≤ 1 :=
      teardrop_radial_scale_le_one z (collarCirclePoint w)
        (norm_collarCirclePoint w)
        (collarCirclePoint_ne_cusp w hs)
        (by
          dsimp [scale]
          nlinarith [collarScale_half_le w hs])
        hscale
    have hscaleHalf : scale = (2 : ℝ)⁻¹ := by
      have hhalf := collarScale_half_le w hs
      dsimp [scale] at hhalf ⊢
      nlinarith
    have hy : w.val.im = chordHeight w := by
      have hden : 4 * chordHeight w ^ 2 ≠ 0 := by
        positivity
      dsimp [scale] at hscaleHalf
      rw [div_eq_iff hden] at hscaleHalf
      norm_num at hscaleHalf
      have hspos : 0 < chordHeight w :=
        (chordHeight_nonneg w).lt_of_ne' hs
      nlinarith
    have htd :
        teardropMap z =
          teardropMap (collarCirclePoint w) := by
      have hμeq : 2 * scale = 1 := by
        rw [hscaleHalf]
        norm_num
      simpa [hμeq] using hscale
    have hzcircle : z = collarCirclePoint w := by
      apply PolygonCell.ext
      exact teardropMap_injective htd
    obtain ⟨u, hu⟩ :=
      exists_side_zero_digon_eq_of_im_eq_chordHeight w hy
    have hgen :=
      Relation.EqvGen.rel _ _
        (DiskSquare.ParamChildSeamGenerator.glue
          (l := 0) (r := 1) (unitInterval.symm u))
    rw [← hu] at hzcircle ⊢
    have hc :=
      collarCirclePoint_side_zero_digon_symm
        (unitInterval.symm u)
    simp only [unitInterval.symm_symm] at hc hgen
    rw [hzcircle, hc]
    exact hgen
theorem monogonMap_injective :
    Function.Injective monogonMap := by
  intro z w hzw
  unfold monogonMap at hzw
  have hhalf :
      ((((2 : ℝ)⁻¹ : ℝ) : ℂ)) ≠ 0 := by norm_num
  have htd :
      teardropMap z = teardropMap w :=
    mul_left_cancel₀ hhalf hzw
  apply PolygonCell.ext
  exact teardropMap_injective htd
theorem baseChildPairMap_eqvGen_of_eq
    {x y : BaseChildPair}
    (hxy : baseChildPairMap x = baseChildPairMap y) :
    Relation.EqvGen
      (DiskSquare.ParamChildSeamGenerator 0 1) x y := by
  cases x with
  | inl z =>
      cases y with
      | inl w =>
          have hzw : monogonMap z = monogonMap w :=
            congrArg Subtype.val hxy
          have heq := monogonMap_injective hzw
          subst w
          exact Relation.EqvGen.refl _
      | inr w =>
          exact baseChildPair_eqvGen_inl_inr_of_map_eq z w
            (congrArg Subtype.val hxy)
  | inr z =>
      cases y with
      | inl w =>
          exact Relation.EqvGen.symm _ _
            (baseChildPair_eqvGen_inl_inr_of_map_eq w z
              (congrArg Subtype.val hxy).symm)
      | inr w =>
          exact baseChildPair_eqvGen_inr_inr_of_map_eq z w
            (congrArg Subtype.val hxy)
theorem baseChildGluingMap_injective :
    Function.Injective baseChildGluingMap := by
  intro q r hqr
  induction q using Quotient.inductionOn' with
  | _ x =>
      induction r using Quotient.inductionOn' with
      | _ y =>
          apply Quotient.sound
          apply baseChildPairMap_eqvGen_of_eq
          simpa only [baseChildGluingMap_mk] using hqr
theorem collarCirclePoint_eq_cusp_of_chordHeight_eq_zero
    (z : PolygonCell 2) (hs : chordHeight z = 0) :
    (collarCirclePoint z).val = 1 := by
  change collarCircleValue z = 1
  unfold collarCircleValue
  rw [hs]
  simp only [Complex.ofReal_zero, zero_mul, sub_zero]
  have hsSq := chordHeight_sq z
  rw [hs] at hsSq
  exact_mod_cast (by nlinarith [hsSq] :
    z.val.re ^ 2 = (1 : ℝ))
theorem exists_collarMap_eq_smul_teardropMap
    (q : PolygonCell 1) (hqnorm : ‖q.val‖ = 1)
    (hqcusp : q.val ≠ 1) {a : ℝ}
    (haHalf : (2 : ℝ)⁻¹ ≤ a) (haOne : a ≤ 1) :
    ∃ w : PolygonCell 2,
      collarMap w = (a : ℂ) * teardropMap q := by
  have hqSphere :
      q.val ∈ Metric.sphere (0 : ℂ) 1 := by
    exact mem_sphere_zero_iff_norm.mpr hqnorm
  obtain ⟨i, t, hit⟩ :=
    PolygonCell.exists_side_eq_of_mem_sphere
      (n := 1) (by omega) q hqSphere
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  let upper : PolygonCell 2 :=
    PolygonCell.side (0 : Fin 2) (unitInterval.symm t)
  have hcircle :
      collarCirclePoint upper = q := by
    rw [collarCirclePoint_side_zero_digon_symm]
    exact hit
  have hheight : chordHeight upper ≠ 0 := by
    intro hs
    apply hqcusp
    rw [← hcircle]
    exact collarCirclePoint_eq_cusp_of_chordHeight_eq_zero
      upper hs
  let s : ℝ := chordHeight upper
  let y : ℝ := s * (3 - 4 * a)
  have hs0 : 0 ≤ s := chordHeight_nonneg upper
  have hspos : 0 < s := hs0.lt_of_ne' (by
    simpa [s] using hheight)
  have hfactorLower : -1 ≤ 3 - 4 * a := by
    nlinarith
  have hfactorUpper : 3 - 4 * a ≤ 1 := by
    nlinarith
  have hyBounds : -s ≤ y ∧ y ≤ s := by
    dsimp [y]
    constructor <;> nlinarith
  have hySq : y ^ 2 ≤ s ^ 2 := by
    exact sq_le_sq' hyBounds.1 hyBounds.2
  let w : PolygonCell 2 :=
    ⟨Complex.mk upper.val.re y, by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hupperSq := chordHeight_sq upper
      have hnormSq :
          Complex.normSq (Complex.mk upper.val.re y) ≤ 1 := by
        rw [Complex.normSq_apply]
        change
          upper.val.re * upper.val.re + y * y ≤ 1
        nlinarith
      rw [Complex.normSq_eq_norm_sq] at hnormSq
      nlinarith [norm_nonneg (Complex.mk upper.val.re y)]⟩
  have hwHeight : chordHeight w = s := by
    have hwSq := chordHeight_sq w
    have hupperSq := chordHeight_sq upper
    have hwre : w.val.re = upper.val.re := by rfl
    rw [hwre] at hwSq
    have hw0 := chordHeight_nonneg w
    nlinarith
  have hwCircle : collarCirclePoint w = q := by
    rw [← hcircle]
    apply PolygonCell.ext
    unfold collarCirclePoint collarCircleValue
    dsimp only [w]
    rw [hwHeight]
  refine ⟨w, ?_⟩
  have hwHeightNe : chordHeight w ≠ 0 := by
    rw [hwHeight]
    exact hspos.ne'
  rw [collarMap_eq_smul_teardropMap w hwHeightNe,
    hwCircle]
  congr 2
  rw [hwHeight]
  change
    (3 * s ^ 2 - s * y) / (4 * s ^ 2) = a
  dsimp [y]
  field_simp [hspos.ne']
  ring
theorem exists_teardrop_boundary_scale
    (z : PolygonCell 1) (hz : z.val ≠ 1) :
    ∃ q : PolygonCell 1, ∃ a : ℝ,
      ‖q.val‖ = 1 ∧ q.val ≠ 1 ∧
        0 < a ∧ a ≤ 1 ∧
          teardropMap z = (a : ℂ) * teardropMap q := by
  let u : ℂ := 1 - z.val
  have hu : u ≠ 0 := by
    intro hu0
    apply hz
    dsimp [u] at hu0
    linear_combination -hu0
  have huSqPos : 0 < Complex.normSq u :=
    Complex.normSq_pos.mpr hu
  have hzNormSq : Complex.normSq z.val ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_le_one z, norm_nonneg z.val]
  have huSqLe : Complex.normSq u ≤ 2 * u.re := by
    rw [Complex.normSq_apply] at hzNormSq
    rw [Complex.normSq_apply]
    dsimp [u]
    simp only [zero_sub]
    nlinarith
  have hurePos : 0 < u.re := by
    nlinarith
  let r : ℝ := 2 * u.re / Complex.normSq u
  have hrPos : 0 < r := by
    dsimp [r]
    positivity
  have hrOne : 1 ≤ r := by
    dsimp [r]
    rw [le_div_iff₀ huSqPos]
    simpa using huSqLe
  let qval : ℂ := 1 - (r : ℂ) * u
  have hqNormSq : Complex.normSq qval = 1 := by
    rw [Complex.normSq_apply]
    simp only [qval, Complex.sub_re, Complex.one_re,
      Complex.re_ofReal_mul, Complex.sub_im, Complex.one_im,
      Complex.im_ofReal_mul, zero_sub]
    have huApply := Complex.normSq_apply u
    dsimp [r]
    field_simp [huSqPos.ne']
    nlinarith
  have hqNorm : ‖qval‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at hqNormSq
    nlinarith [norm_nonneg qval]
  let q : PolygonCell 1 :=
    ⟨qval, by
      simp [Metric.mem_closedBall, dist_zero_right,
        hqNorm]⟩
  have hqne : q.val ≠ 1 := by
    intro hq
    have hmul : (r : ℂ) * u = 0 := by
      dsimp [q, qval] at hq
      linear_combination -hq
    rcases mul_eq_zero.mp hmul with hr | hu0
    · have hrCast : (r : ℂ) ≠ 0 := by
        exact_mod_cast hrPos.ne'
      exact hrCast hr
    · exact hu hu0
  let a : ℝ := (r ^ 2)⁻¹
  have haPos : 0 < a := by
    dsimp [a]
    positivity
  have haOne : a ≤ 1 := by
    dsimp [a]
    rw [inv_le_one₀ (by positivity)]
    nlinarith [sq_nonneg r]
  have hscale :
      teardropMap z = (a : ℂ) * teardropMap q := by
    unfold teardropMap
    change u ^ 2 =
      (a : ℂ) * (1 - q.val) ^ 2
    have hqdiff : (1 : ℂ) - q.val = (r : ℂ) * u := by
      dsimp [q, qval]
      ring
    rw [hqdiff, mul_pow]
    dsimp [a]
    have hrne : r ≠ 0 := hrPos.ne'
    push_cast
    field_simp [hrne]
  exact ⟨q, a, by simpa [q] using hqNorm,
    hqne, haPos, haOne, hscale⟩
theorem baseChildGluingMap_surjective :
    Function.Surjective baseChildGluingMap := by
  rintro ⟨x, z, rfl⟩
  by_cases hz : z.val = 1
  · let p : PolygonCell 1 :=
      PolygonCell.side (0 : Fin 1) 0
    refine ⟨@Quotient.mk'' BaseChildPair
      (DiskSquare.paramChildSeamSetoid 0 1) (.inl p), ?_⟩
    apply Subtype.ext
    change monogonMap p = teardropMap z
    have hp : p.val = 1 := by
      dsimp [p]
      change
        (Circle.exp
          (PolygonCell.sideAngle (0 : Fin 1) 0) : ℂ) = 1
      simp [PolygonCell.sideAngle]
    unfold monogonMap teardropMap
    rw [hz, hp]
    ring
  · obtain ⟨q, a, hqnorm, hqne, haPos, haOne, hscale⟩ :=
      exists_teardrop_boundary_scale z hz
    by_cases haHalf : a ≤ (2 : ℝ)⁻¹
    · have hb0 : 0 ≤ 2 * a := by positivity
      have hb1 : 2 * a ≤ 1 := by
        norm_num at haHalf ⊢
        linarith
      obtain ⟨v, hv⟩ :=
        smul_teardropMap_mem_range q hb0 hb1
      refine ⟨@Quotient.mk'' BaseChildPair
        (DiskSquare.paramChildSeamSetoid 0 1) (.inl v), ?_⟩
      apply Subtype.ext
      change monogonMap v = teardropMap z
      unfold monogonMap
      rw [hv, hscale]
      push_cast
      norm_num
      ring
    · have haHalf' : (2 : ℝ)⁻¹ ≤ a :=
        le_of_not_ge haHalf
      obtain ⟨w, hw⟩ :=
        exists_collarMap_eq_smul_teardropMap
          q hqnorm hqne haHalf' haOne
      refine ⟨@Quotient.mk'' BaseChildPair
        (DiskSquare.paramChildSeamSetoid 0 1) (.inr w), ?_⟩
      apply Subtype.ext
      change collarMap w = teardropMap z
      rw [hw, hscale]
noncomputable def baseChildGluingHomeomorph :
    DiskSquare.ParamChildGluing 0 1 ≃ₜ Teardrop := by
  let e : DiskSquare.ParamChildGluing 0 1 ≃ Teardrop :=
    Equiv.ofBijective baseChildGluingMap
      ⟨baseChildGluingMap_injective,
        baseChildGluingMap_surjective⟩
  exact Continuous.homeoOfEquivCompactToT2
    (f := e) baseChildGluingMap.continuous
@[simp]
theorem baseChildGluingHomeomorph_apply
    (q : DiskSquare.ParamChildGluing 0 1) :
    baseChildGluingHomeomorph q = baseChildGluingMap q :=
  rfl
noncomputable def baseSourceChildGluingHomeomorph :
    PolygonCell 1 ≃ₜ DiskSquare.ParamChildGluing 0 1 :=
  teardropHomeomorph.trans baseChildGluingHomeomorph.symm
theorem side_one_digon_val (t : unitInterval) :
    (PolygonCell.side (1 : Fin 2) t : PolygonCell 2).val =
      (Circle.exp (Real.pi * (1 + (t : ℝ))) : ℂ) := by
  change
    (Circle.exp
        (PolygonCell.sideAngle (1 : Fin 2) t) : ℂ) =
      (Circle.exp (Real.pi * (1 + (t : ℝ))) : ℂ)
  congr 2
  unfold PolygonCell.sideAngle
  norm_num
  ring
theorem side_one_digon_im (t : unitInterval) :
    (PolygonCell.side (1 : Fin 2) t : PolygonCell 2).val.im =
      -Real.sin (Real.pi * (t : ℝ)) := by
  rw [side_one_digon_val]
  simp only [Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im]
  have hangle :
      Real.pi * (1 + (t : ℝ)) =
        Real.pi * (t : ℝ) + Real.pi := by ring
  rw [hangle, Real.sin_add_pi]
theorem chordHeight_side_one_digon (t : unitInterval) :
    chordHeight (PolygonCell.side (1 : Fin 2) t) =
      Real.sin (Real.pi * (t : ℝ)) := by
  let z : PolygonCell 2 := PolygonCell.side (1 : Fin 2) t
  let θ : ℝ := Real.pi * (t : ℝ)
  have hθ0 : 0 ≤ θ := mul_nonneg Real.pi_pos.le t.property.1
  have hθπ : θ ≤ Real.pi := by
    dsimp [θ]
    nlinarith [Real.pi_pos, t.property.2]
  have hsin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
  have him : z.val.im = -Real.sin θ := by
    simpa [z, θ] using side_one_digon_im t
  have hnormSq : Complex.normSq z.val = 1 := by
    have hmem :=
      PolygonCell.side_mem_sphere (1 : Fin 2) t
    rw [Metric.mem_sphere, Complex.dist_eq,
      sub_zero] at hmem
    rw [Complex.normSq_eq_norm_sq, hmem]
    norm_num
  rw [Complex.normSq_apply] at hnormSq
  have hsSq := chordHeight_sq z
  have hs0 := chordHeight_nonneg z
  change chordHeight z = Real.sin θ
  rw [him] at hnormSq
  nlinarith
theorem collarCirclePoint_side_one_digon (t : unitInterval) :
    collarCirclePoint (PolygonCell.side (1 : Fin 2) t) =
      PolygonCell.side (0 : Fin 1) t := by
  apply PolygonCell.ext
  let z : PolygonCell 2 := PolygonCell.side (1 : Fin 2) t
  have hheight :
      chordHeight z = Real.sin (Real.pi * (t : ℝ)) := by
    simpa [z] using chordHeight_side_one_digon t
  have him :
      z.val.im = -Real.sin (Real.pi * (t : ℝ)) := by
    simpa [z] using side_one_digon_im t
  have hlower :
      ((z.val.re : ℂ) -
          (chordHeight z : ℂ) * Complex.I) = z.val := by
    apply Complex.ext
    · simp
    · simp only [Complex.sub_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_re,
        Complex.I_im, zero_mul, mul_one, add_zero]
      rw [hheight, him]
      ring
  change collarCircleValue z =
    (PolygonCell.side (0 : Fin 1) t : PolygonCell 1).val
  unfold collarCircleValue
  rw [hlower]
  rw [side_one_digon_val]
  change
    ((Circle.exp (Real.pi * (1 + (t : ℝ))) : ℂ) ^ 2) =
      (Circle.exp
        (PolygonCell.sideAngle (0 : Fin 1) t) : ℂ)
  rw [pow_two, ← Circle.coe_mul, ← Circle.exp_add]
  apply congrArg (fun q : Circle ↦ (q : ℂ))
  apply Circle.exp_eq_exp.mpr
  refine ⟨1, ?_⟩
  simp only [PolygonCell.sideAngle, Fin.val_zero,
    Nat.cast_one, div_one, Int.cast_one, one_mul]
  ring
theorem collarMap_eq_teardropMap_collarCirclePoint_of_im_eq_neg
    (z : PolygonCell 2)
    (hy : z.val.im = -chordHeight z) :
    collarMap z = teardropMap (collarCirclePoint z) := by
  unfold collarMap
  rw [hy, teardropMap_collarCirclePoint]
  push_cast
  ring
theorem collarMap_old_side (t : unitInterval) :
    collarMap (PolygonCell.side (1 : Fin 2) t) =
      teardropMap (PolygonCell.side (0 : Fin 1) t) := by
  rw [collarMap_eq_teardropMap_collarCirclePoint_of_im_eq_neg,
    collarCirclePoint_side_one_digon]
  rw [side_one_digon_im, chordHeight_side_one_digon]
theorem baseSourceChildGluingHomeomorph_side
    (t : unitInterval) :
    baseSourceChildGluingHomeomorph
        (PolygonCell.side (0 : Fin 1) t) =
      @Quotient.mk'' BaseChildPair
        (DiskSquare.paramChildSeamSetoid 0 1)
        (.inr (PolygonCell.side (1 : Fin 2) t)) := by
  apply baseChildGluingHomeomorph.injective
  rw [baseSourceChildGluingHomeomorph,
    Homeomorph.trans_apply, Homeomorph.apply_symm_apply,
    baseChildGluingHomeomorph_apply,
    baseChildGluingMap_mk]
  apply Subtype.ext
  rw [teardropHomeomorph_apply_val,
    baseChildPairMap_inr]
  exact (collarMap_old_side t).symm
def rightDegenerateWeights (r : ℕ) : List ℕ :=
  r :: List.replicate r 1
@[simp]
theorem rightDegenerateWeights_length (r : ℕ) :
    (rightDegenerateWeights r).length = r + 1 := by
  simp [rightDegenerateWeights]
@[simp]
theorem rightDegenerateWeights_sum (r : ℕ) :
    (rightDegenerateWeights r).sum = 2 * r := by
  simp [rightDegenerateWeights]
  omega
theorem rightDegenerateWeights_positive
    {r : ℕ} (hr : 0 < r) :
    WeightedCircle.Positive (rightDegenerateWeights r) := by
  intro w hw
  simp only [rightDegenerateWeights, List.mem_cons,
    List.mem_replicate] at hw
  rcases hw with rfl | ⟨_, rfl⟩
  · exact hr
  · norm_num
theorem rightDegenerateWeights_ne_nil (r : ℕ) :
    rightDegenerateWeights r ≠ [] := by
  simp [rightDegenerateWeights]
theorem rightDegenerateWeights_get_zero (r : ℕ) :
    (rightDegenerateWeights r).get
        ⟨0, by simp⟩ = r := by
  simp [rightDegenerateWeights]
theorem rightDegenerateWeights_take_succ
    (r : ℕ) (i : Fin r) :
    (rightDegenerateWeights r).take (i.val + 1) =
      r :: List.replicate i.val 1 := by
  simp [rightDegenerateWeights, List.take_succ_cons]
theorem rightDegenerateWeights_get_succ
    (r : ℕ) (i : Fin r) :
    (rightDegenerateWeights r).get
        ⟨i.val + 1, by
          simp only [rightDegenerateWeights_length]
          omega⟩ = 1 := by
  simp [rightDegenerateWeights]
noncomputable def oldSideParameter
    {r : ℕ} (hr : 0 < r) (i : Fin r)
    (t : unitInterval) : unitInterval :=
  ⟨((i.val : ℝ) + (t : ℝ)) / r,
    div_nonneg (add_nonneg (Nat.cast_nonneg _) t.property.1)
      (Nat.cast_nonneg _),
    by
      rw [div_le_one (by positivity)]
      have hi : (i.val : ℝ) + 1 ≤ r := by
        exact_mod_cast i.isLt
      linarith [t.property.2]⟩
noncomputable def rightBoundaryHomeomorph
    (r : ℕ) (hr : 0 < r) : Circle ≃ₜ Circle :=
  WeightedCircle.circleHomeomorph
    (rightDegenerateWeights r)
    (rightDegenerateWeights_positive hr)
    (rightDegenerateWeights_ne_nil r)
noncomputable def rightCellHomeomorph
    (r : ℕ) (hr : 0 < r) :
    PolygonCell (r + 1) ≃ₜ PolygonCell 2 :=
  PolygonCell.radialHomeomorph
    (rightBoundaryHomeomorph r hr)
noncomputable def sourceCellHomeomorph
    (r : ℕ) : PolygonCell r ≃ₜ PolygonCell 1 :=
  PolygonCell.radialHomeomorph (Homeomorph.refl Circle)
theorem rightBoundaryHomeomorph_fresh
    (r : ℕ) (hr : 0 < r) (t : unitInterval) :
    rightBoundaryHomeomorph r hr
        (Circle.exp
          (PolygonCell.sideAngle (0 : Fin (r + 1)) t)) =
      Circle.exp
        (PolygonCell.sideAngle (0 : Fin 2) t) := by
  have h :=
    WeightedCircle.circleHomeomorph_exp_index_add'
      (rightDegenerateWeights r)
      (rightDegenerateWeights_positive hr)
      (rightDegenerateWeights_ne_nil r)
      ⟨0, by simp⟩ t
  rw [show PolygonCell.sideAngle (0 : Fin (r + 1)) t =
      2 * Real.pi / (rightDegenerateWeights r).length *
        ((0 : ℝ) + (t : ℝ)) by
    unfold PolygonCell.sideAngle
    simp only [rightDegenerateWeights_length,
      Fin.val_zero, Nat.cast_zero, zero_add]
    ring]
  unfold rightBoundaryHomeomorph
  have h' := h
  simp only [Nat.cast_zero, zero_add] at h'
  simp only [zero_add]
  rw [h']
  apply Circle.exp_eq_exp.mpr
  refine ⟨0, ?_⟩
  simp only [rightDegenerateWeights_sum,
    List.take_zero, List.sum_nil,
    rightDegenerateWeights_get_zero,
    Nat.cast_zero, zero_add, Int.cast_zero,
    zero_mul, add_zero]
  unfold PolygonCell.sideAngle
  simp only [Fin.val_zero, Nat.cast_zero, zero_add]
  have hrReal : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  field_simp [hrReal]
theorem rightBoundaryHomeomorph_old
    (r : ℕ) (hr : 0 < r) (i : Fin r)
    (t : unitInterval) :
    rightBoundaryHomeomorph r hr
        (Circle.exp
          (PolygonCell.sideAngle (i.addNat 1) t)) =
      Circle.exp
        (PolygonCell.sideAngle (1 : Fin 2)
          (oldSideParameter hr i t)) := by
  let j : Fin (rightDegenerateWeights r).length :=
    ⟨i.val + 1, by
      simp only [rightDegenerateWeights_length]
      omega⟩
  have h :=
    WeightedCircle.circleHomeomorph_exp_index_add'
      (rightDegenerateWeights r)
      (rightDegenerateWeights_positive hr)
      (rightDegenerateWeights_ne_nil r) j t
  rw [show PolygonCell.sideAngle (i.addNat 1) t =
      2 * Real.pi / (rightDegenerateWeights r).length *
        ((j : ℝ) + (t : ℝ)) by
    unfold PolygonCell.sideAngle
    simp only [rightDegenerateWeights_length, j,
      Fin.val_addNat]
    ring]
  unfold rightBoundaryHomeomorph
  rw [h]
  apply Circle.exp_eq_exp.mpr
  refine ⟨0, ?_⟩
  have hget :
      (rightDegenerateWeights r).get j = 1 := by
    dsimp [j]
    exact rightDegenerateWeights_get_succ r i
  rw [hget]
  rw [rightDegenerateWeights_take_succ]
  simp only [rightDegenerateWeights_sum,
    List.sum_cons, List.sum_replicate,
    nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat,
    Int.cast_zero, zero_mul, add_zero]
  unfold PolygonCell.sideAngle oldSideParameter
  simp only [Fin.val_one, Nat.cast_one]
  have hrReal : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  field_simp [hrReal]
  ring
theorem rightCellHomeomorph_fresh
    (r : ℕ) (hr : 0 < r) (t : unitInterval) :
    rightCellHomeomorph r hr
        (PolygonCell.side (0 : Fin (r + 1)) t) =
      PolygonCell.side (0 : Fin 2) t := by
  unfold rightCellHomeomorph
  change
    PolygonCell.radialHomeomorph
        (rightBoundaryHomeomorph r hr)
        (PolygonCell.ofCircle (r + 1)
          (Circle.exp
            (PolygonCell.sideAngle (0 : Fin (r + 1)) t))) =
      PolygonCell.ofCircle 2
        (Circle.exp
          (PolygonCell.sideAngle (0 : Fin 2) t))
  rw [PolygonCell.radialHomeomorph_ofCircle,
    rightBoundaryHomeomorph_fresh]
theorem rightCellHomeomorph_old
    (r : ℕ) (hr : 0 < r) (i : Fin r)
    (t : unitInterval) :
    rightCellHomeomorph r hr
        (PolygonCell.side (i.addNat 1) t) =
      PolygonCell.side (1 : Fin 2)
        (oldSideParameter hr i t) := by
  unfold rightCellHomeomorph
  change
    PolygonCell.radialHomeomorph
        (rightBoundaryHomeomorph r hr)
        (PolygonCell.ofCircle (r + 1)
          (Circle.exp
            (PolygonCell.sideAngle (i.addNat 1) t))) =
      PolygonCell.ofCircle 2
        (Circle.exp
          (PolygonCell.sideAngle (1 : Fin 2)
            (oldSideParameter hr i t)))
  rw [PolygonCell.radialHomeomorph_ofCircle,
    rightBoundaryHomeomorph_old]
theorem sourceCellHomeomorph_side
    (r : ℕ) (hr : 0 < r) (i : Fin r)
    (t : unitInterval) :
    sourceCellHomeomorph r
        (PolygonCell.side i t) =
      PolygonCell.side (0 : Fin 1)
        (oldSideParameter hr i t) := by
  unfold sourceCellHomeomorph
  change
    PolygonCell.radialHomeomorph
        (Homeomorph.refl Circle)
        (PolygonCell.ofCircle r
          (Circle.exp (PolygonCell.sideAngle i t))) =
      PolygonCell.ofCircle 1
        (Circle.exp
          (PolygonCell.sideAngle (0 : Fin 1)
            (oldSideParameter hr i t)))
  rw [PolygonCell.radialHomeomorph_ofCircle]
  apply congrArg (PolygonCell.ofCircle 1)
  apply Circle.exp_eq_exp.mpr
  refine ⟨0, ?_⟩
  unfold PolygonCell.sideAngle oldSideParameter
  simp only [Fin.val_zero, Nat.cast_zero,
    Nat.cast_one, zero_add, div_one,
    Int.cast_zero, zero_mul, add_zero]
  ring
noncomputable def childPairBaseHomeomorph
    (r : ℕ) (hr : 0 < r) :
    DiskSquare.ChildPair 0 r ≃ₜ BaseChildPair :=
  Homeomorph.sumCongr
    (Homeomorph.refl (PolygonCell 1))
    (rightCellHomeomorph r hr)
@[simp]
theorem childPairBaseHomeomorph_inr
    (r : ℕ) (hr : 0 < r)
    (z : PolygonCell (r + 1)) :
    childPairBaseHomeomorph r hr (.inr z) =
      .inr (rightCellHomeomorph r hr z) :=
  rfl
theorem rightCellHomeomorph_symm_fresh
    (r : ℕ) (hr : 0 < r) (t : unitInterval) :
    (rightCellHomeomorph r hr).symm
        (PolygonCell.side (0 : Fin 2) t) =
      PolygonCell.side (0 : Fin (r + 1)) t := by
  apply (rightCellHomeomorph r hr).injective
  rw [Homeomorph.apply_symm_apply,
    rightCellHomeomorph_fresh]
theorem childPairBase_generator_map
    (r : ℕ) (hr : 0 < r)
    {x y : DiskSquare.ChildPair 0 r}
    (hxy : DiskSquare.ParamChildSeamGenerator 0 r x y) :
    DiskSquare.ParamChildSeamGenerator 0 1
      (childPairBaseHomeomorph r hr x)
      (childPairBaseHomeomorph r hr y) := by
  cases hxy with
  | glue t =>
      change
        DiskSquare.ParamChildSeamGenerator 0 1
          (.inl (PolygonCell.side (0 : Fin 1) t))
          (.inr
            (rightCellHomeomorph r hr
              (PolygonCell.side (0 : Fin (r + 1))
                (unitInterval.symm t))))
      rw [rightCellHomeomorph_fresh]
      exact DiskSquare.ParamChildSeamGenerator.glue t
theorem childPairBase_generator_comap
    (r : ℕ) (hr : 0 < r)
    {x y : BaseChildPair}
    (hxy : DiskSquare.ParamChildSeamGenerator 0 1 x y) :
    DiskSquare.ParamChildSeamGenerator 0 r
      ((childPairBaseHomeomorph r hr).symm x)
      ((childPairBaseHomeomorph r hr).symm y) := by
  cases hxy with
  | glue t =>
      change
        DiskSquare.ParamChildSeamGenerator 0 r
          (.inl (PolygonCell.side (0 : Fin 1) t))
          (.inr
            ((rightCellHomeomorph r hr).symm
              (PolygonCell.side (0 : Fin 2)
                (unitInterval.symm t))))
      rw [rightCellHomeomorph_symm_fresh]
      exact DiskSquare.ParamChildSeamGenerator.glue t
theorem childPairBase_eqvGen_iff
    (r : ℕ) (hr : 0 < r)
    (x y : DiskSquare.ChildPair 0 r) :
    Relation.EqvGen
        (DiskSquare.ParamChildSeamGenerator 0 r) x y ↔
      Relation.EqvGen
        (DiskSquare.ParamChildSeamGenerator 0 1)
        (childPairBaseHomeomorph r hr x)
        (childPairBaseHomeomorph r hr y) := by
  constructor
  · intro hxy
    induction hxy with
    | rel _ _ h =>
        exact Relation.EqvGen.rel _ _
          (childPairBase_generator_map r hr h)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ =>
        exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro hxy
    let e := childPairBaseHomeomorph r hr
    have hcomap :
        ∀ {u v : BaseChildPair},
          Relation.EqvGen
              (DiskSquare.ParamChildSeamGenerator 0 1)
              u v →
            Relation.EqvGen
              (DiskSquare.ParamChildSeamGenerator 0 r)
              (e.symm u) (e.symm v) := by
      intro u v huv
      induction huv with
      | rel _ _ h =>
          exact Relation.EqvGen.rel _ _
            (childPairBase_generator_comap r hr h)
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ =>
          exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    simpa only [e, Homeomorph.symm_apply_apply] using
      hcomap hxy
noncomputable def childGluingBaseHomeomorph
    (r : ℕ) (hr : 0 < r) :
    DiskSquare.ParamChildGluing 0 r ≃ₜ
      DiskSquare.ParamChildGluing 0 1 :=
  Homeomorph.Quotient.congr
    (childPairBaseHomeomorph r hr)
    (childPairBase_eqvGen_iff r hr)
@[simp]
theorem childGluingBaseHomeomorph_mk
    (r : ℕ) (hr : 0 < r)
    (x : DiskSquare.ChildPair 0 r) :
    childGluingBaseHomeomorph r hr
        (@Quotient.mk'' (DiskSquare.ChildPair 0 r)
          (DiskSquare.paramChildSeamSetoid 0 r) x) =
      @Quotient.mk'' BaseChildPair
        (DiskSquare.paramChildSeamSetoid 0 1)
        (childPairBaseHomeomorph r hr x) :=
  rfl
noncomputable def sourceChildGluingHomeomorph
    (r : ℕ) (hr : 0 < r) :
    PolygonCell r ≃ₜ DiskSquare.ParamChildGluing 0 r :=
  (sourceCellHomeomorph r).trans
    (baseSourceChildGluingHomeomorph.trans
      (childGluingBaseHomeomorph r hr).symm)
theorem sourceChildGluingHomeomorph_side
    (r : ℕ) (hr : 0 < r) (i : Fin r)
    (t : unitInterval) :
    sourceChildGluingHomeomorph r hr
        (PolygonCell.side i t) =
      @Quotient.mk'' (DiskSquare.ChildPair 0 r)
        (DiskSquare.paramChildSeamSetoid 0 r)
        (.inr (PolygonCell.side (i.addNat 1) t)) := by
  apply (childGluingBaseHomeomorph r hr).injective
  rw [sourceChildGluingHomeomorph,
    Homeomorph.trans_apply, Homeomorph.trans_apply,
    Homeomorph.apply_symm_apply,
    childGluingBaseHomeomorph_mk,
    childPairBaseHomeomorph_inr,
    sourceCellHomeomorph_side,
    rightCellHomeomorph_old]
  exact baseSourceChildGluingHomeomorph_side
    (oldSideParameter hr i t)
end P2DegenerateDisk
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ClassificationOfSurfaces.FiniteCyclicP2DegenerateRealization -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
namespace FiniteCyclicPresentation
open SurfaceCellComplex
namespace P2
theorem leftLength_eq_zero
    {P : FiniteCyclicPresentation} {cut : P2Cut P}
    (hleft : cut.left = []) :
    cut.left.length = 0 := by
  simp [hleft]
noncomputable def rightDegenerateCutSideIndex
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (_hleft : cut.left = []) (hr : 0 < cut.right.length)
    (i : Fin (P.boundary cut.face.face).length) :
    Fin cut.right.length :=
  ⟨(i.val + positiveCutRotation P cut horientation) %
      cut.right.length,
    Nat.mod_lt _ hr⟩
@[simp]
theorem rightDegenerateCutSideIndex_val
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (i : Fin (P.boundary cut.face.face).length) :
    (rightDegenerateCutSideIndex
      P cut horientation hleft hr i).val =
      (i.val + positiveCutRotation P cut horientation) %
        cut.right.length :=
  rfl
theorem sourceBoundaryLength_eq_rightLength
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (hleft : cut.left = []) :
    (P.boundary cut.face.face).length =
      cut.right.length := by
  rw [sourceBoundaryLength_eq_cutLength P cut,
    hleft]
  simp
theorem rightDegenerateCutSideIndex_injective
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length) :
    Function.Injective
      (rightDegenerateCutSideIndex
        P cut horientation hleft hr) := by
  intro i j hij
  have hmod :
      i.val + positiveCutRotation P cut horientation ≡
        j.val + positiveCutRotation P cut horientation
          [MOD cut.right.length] :=
    congrArg Fin.val hij
  have hcancel :
      i.val ≡ j.val [MOD cut.right.length] :=
    Nat.ModEq.add_right_cancel'
      (positiveCutRotation P cut horientation) hmod
  apply Fin.ext
  unfold Nat.ModEq at hcancel
  rw [← sourceBoundaryLength_eq_rightLength P cut hleft,
    Nat.mod_eq_of_lt i.isLt,
    Nat.mod_eq_of_lt j.isLt] at hcancel
  exact hcancel
theorem rightDegenerateCutSideIndex_surjective
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length) :
    Function.Surjective
      (rightDegenerateCutSideIndex
        P cut horientation hleft hr) := by
  exact ((Fintype.bijective_iff_injective_and_card
    (rightDegenerateCutSideIndex
      P cut horientation hleft hr)).2
      ⟨rightDegenerateCutSideIndex_injective
          P cut horientation hleft hr,
        by
          simp only [Fintype.card_fin]
          exact sourceBoundaryLength_eq_rightLength
            P cut hleft⟩).2
theorem right_get_rightDegenerateCutSideIndex
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (i : Fin (P.boundary cut.face.face).length) :
    cut.right[
        (rightDegenerateCutSideIndex
          P cut horientation hleft hr i).val] =
      (P.boundary cut.face.face)[i.val] := by
  have hiCut :
      i.val < (cut.left ++ cut.right).length := by
    rw [hleft, List.nil_append,
      ← sourceBoundaryLength_eq_rightLength P cut hleft]
    exact i.isLt
  have hpoint :=
    congrArg (fun word => word[i.val]?)
      (rotate_cutBoundary_eq_sourceBoundary
        P cut horientation)
  rw [List.getElem?_rotate hiCut] at hpoint
  rw [hleft, List.nil_append] at hpoint
  rw [List.getElem?_eq_getElem
      (Nat.mod_lt _ hr),
    List.getElem?_eq_getElem i.isLt] at hpoint
  exact Option.some.inj (by
    simpa [rightDegenerateCutSideIndex] using hpoint)
noncomputable def zeroLeftCellHomeomorph
    {l : ℕ} (hl : l = 0) :
    PolygonCell 1 ≃ₜ PolygonCell (l + 1) :=
  PolygonCell.rotateHomeomorph (by omega) 0
theorem zeroLeftCellHomeomorph_side
    {l : ℕ} (hl : l = 0) (t : unitInterval) :
    zeroLeftCellHomeomorph hl
        (PolygonCell.side (0 : Fin 1) t) =
      PolygonCell.side (Fin.last l) t := by
  rw [zeroLeftCellHomeomorph]
  have hpos : 0 < l + 1 := by omega
  rw [PolygonCell.rotateHomeomorph_side_of_eq
    (by omega) hpos 0 (0 : Fin 1) t]
  congr 2
  apply Fin.ext
  simp [hl]
noncomputable def zeroLeftChildPairHomeomorph
    {l r : ℕ} (hl : l = 0) :
    DiskSquare.ChildPair 0 r ≃ₜ
      DiskSquare.ChildPair l r :=
  Homeomorph.sumCongr
    (zeroLeftCellHomeomorph hl)
    (Homeomorph.refl (PolygonCell (r + 1)))
theorem zeroLeftChildPair_generator_map
    {l r : ℕ} (hl : l = 0)
    {x y : DiskSquare.ChildPair 0 r}
    (hxy : DiskSquare.ParamChildSeamGenerator 0 r x y) :
    DiskSquare.ParamChildSeamGenerator l r
      (zeroLeftChildPairHomeomorph hl x)
      (zeroLeftChildPairHomeomorph hl y) := by
  cases hxy with
  | glue t =>
      change
        DiskSquare.ParamChildSeamGenerator l r
          (.inl
            (zeroLeftCellHomeomorph hl
              (PolygonCell.side (0 : Fin 1) t)))
          (.inr
            (PolygonCell.side (0 : Fin (r + 1))
              (unitInterval.symm t)))
      rw [zeroLeftCellHomeomorph_side]
      exact DiskSquare.ParamChildSeamGenerator.glue t
theorem zeroLeftCellHomeomorph_symm_side
    {l : ℕ} (hl : l = 0) (t : unitInterval) :
    (zeroLeftCellHomeomorph hl).symm
        (PolygonCell.side (Fin.last l) t) =
      PolygonCell.side (0 : Fin 1) t := by
  apply (zeroLeftCellHomeomorph hl).injective
  rw [Homeomorph.apply_symm_apply,
    zeroLeftCellHomeomorph_side]
theorem zeroLeftChildPair_generator_comap
    {l r : ℕ} (hl : l = 0)
    {x y : DiskSquare.ChildPair l r}
    (hxy : DiskSquare.ParamChildSeamGenerator l r x y) :
    DiskSquare.ParamChildSeamGenerator 0 r
      ((zeroLeftChildPairHomeomorph hl).symm x)
      ((zeroLeftChildPairHomeomorph hl).symm y) := by
  cases hxy with
  | glue t =>
      change
        DiskSquare.ParamChildSeamGenerator 0 r
          (.inl
            ((zeroLeftCellHomeomorph hl).symm
              (PolygonCell.side (Fin.last l) t)))
          (.inr
            (PolygonCell.side (0 : Fin (r + 1))
              (unitInterval.symm t)))
      rw [zeroLeftCellHomeomorph_symm_side]
      exact DiskSquare.ParamChildSeamGenerator.glue t
theorem zeroLeftChildPair_eqvGen_iff
    {l r : ℕ} (hl : l = 0)
    (x y : DiskSquare.ChildPair 0 r) :
    Relation.EqvGen
        (DiskSquare.ParamChildSeamGenerator 0 r) x y ↔
      Relation.EqvGen
        (DiskSquare.ParamChildSeamGenerator l r)
        (zeroLeftChildPairHomeomorph hl x)
        (zeroLeftChildPairHomeomorph hl y) := by
  constructor
  · intro hxy
    induction hxy with
    | rel _ _ h =>
        exact Relation.EqvGen.rel _ _
          (zeroLeftChildPair_generator_map hl h)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ =>
        exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro hxy
    let e :
        DiskSquare.ChildPair 0 r ≃ₜ
          DiskSquare.ChildPair l r :=
      zeroLeftChildPairHomeomorph hl
    have hcomap :
        ∀ {u v : DiskSquare.ChildPair l r},
          Relation.EqvGen
              (DiskSquare.ParamChildSeamGenerator l r) u v →
            Relation.EqvGen
              (DiskSquare.ParamChildSeamGenerator 0 r)
              (e.symm u) (e.symm v) := by
      intro u v huv
      induction huv with
      | rel _ _ h =>
          exact Relation.EqvGen.rel _ _
            (zeroLeftChildPair_generator_comap hl h)
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ =>
          exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    simpa only [e, Homeomorph.symm_apply_apply] using
      hcomap hxy
noncomputable def zeroLeftChildGluingHomeomorph
    {l r : ℕ} (hl : l = 0) :
    DiskSquare.ParamChildGluing 0 r ≃ₜ
      DiskSquare.ParamChildGluing l r :=
  Homeomorph.Quotient.congr
    (zeroLeftChildPairHomeomorph hl)
    (zeroLeftChildPair_eqvGen_iff hl)
@[simp]
theorem zeroLeftChildGluingHomeomorph_mk_inr
    {l r : ℕ} (hl : l = 0)
    (z : PolygonCell (r + 1)) :
    zeroLeftChildGluingHomeomorph hl
        (@Quotient.mk''
          (DiskSquare.ChildPair 0 r)
          (DiskSquare.paramChildSeamSetoid 0 r)
          (.inr z)) =
      @Quotient.mk''
        (DiskSquare.ChildPair l r)
        (DiskSquare.paramChildSeamSetoid l r)
        (.inr z) :=
  rfl
noncomputable def rightDegenerateSelectedCellHomeomorph
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length) :
    PolygonCell (P.boundary cut.face.face).length ≃ₜ
      DiskSquare.ParamChildGluing
        cut.left.length cut.right.length :=
  (PolygonCell.rotateHomeomorph
    (sourceBoundaryLength_eq_rightLength P cut hleft)
    (positiveCutRotation P cut horientation)).trans
    ((P2DegenerateDisk.sourceChildGluingHomeomorph
      cut.right.length hr).trans
      (zeroLeftChildGluingHomeomorph
        (leftLength_eq_zero hleft)))
theorem rightDegenerateSelectedCellHomeomorph_side
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (i : Fin (P.boundary cut.face.face).length)
    (t : unitInterval) :
    rightDegenerateSelectedCellHomeomorph
        P cut horientation hleft hr
        (PolygonCell.side i t) =
      @Quotient.mk''
        (DiskSquare.ChildPair
          cut.left.length cut.right.length)
        (DiskSquare.paramChildSeamSetoid
          cut.left.length cut.right.length)
        (.inr
          (PolygonCell.side
            ((rightDegenerateCutSideIndex
              P cut horientation hleft hr i).addNat 1) t)) := by
  have hrotate :=
    PolygonCell.rotateHomeomorph_side_of_eq
      (sourceBoundaryLength_eq_rightLength P cut hleft)
      hr
      (positiveCutRotation P cut horientation) i t
  rw [rightDegenerateSelectedCellHomeomorph,
    Homeomorph.trans_apply, Homeomorph.trans_apply,
    hrotate,
    P2DegenerateDisk.sourceChildGluingHomeomorph_side,
    zeroLeftChildGluingHomeomorph_mk_inr]
  congr 3
noncomputable def rightDegenerateSelectedFaceMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) :
    PolygonCell (P.boundary cut.face.face).length →
      (split P cut).PolygonalRealization
        (split_isSurfaceValid P cut validP) :=
  positiveChildGluingMap P cut horientation validP ∘
    rightDegenerateSelectedCellHomeomorph
      P cut horientation hleft hr
theorem continuous_rightDegenerateSelectedFaceMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) :
    Continuous (rightDegenerateSelectedFaceMap
      P cut horientation hleft hr validP) :=
  (continuous_positiveChildGluingMap
      P cut horientation validP).comp
    (rightDegenerateSelectedCellHomeomorph
      P cut horientation hleft hr).continuous
theorem rightDegenerateSelectedFaceMap_side
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    (i : Fin (P.boundary cut.face.face).length)
    (t : unitInterval) :
    rightDegenerateSelectedFaceMap
        P cut horientation hleft hr validP
        (PolygonCell.side i t) =
      (split P cut).polygonalMk
        (split_isSurfaceValid P cut validP)
        ⟨rightFace P cut,
          PolygonCell.side
            (positiveRightChildSideIndex P cut horientation
              ((rightDegenerateCutSideIndex
                P cut horientation hleft hr i).addNat 1)) t⟩ := by
  rw [rightDegenerateSelectedFaceMap,
    Function.comp_apply,
    rightDegenerateSelectedCellHomeomorph_side,
    positiveChildGluingMap_mk]
  simp only [positiveChildPairMap, Function.comp_apply,
    positiveChildPairPreMap_inr,
    positiveRightChildCellHomeomorph_side]
noncomputable def rightDegenerateFaceMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) (f : P.Face) :
    PolygonCell (P.boundary f).length →
      (split P cut).PolygonalRealization
        (split_isSurfaceValid P cut validP) := by
  classical
  by_cases hface : f = cut.face.face
  · subst f
    exact rightDegenerateSelectedFaceMap
      P cut horientation hleft hr validP
  · exact retainedFaceMap P cut hface validP
theorem continuous_rightDegenerateFaceMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) (f : P.Face) :
    Continuous (rightDegenerateFaceMap
      P cut horientation hleft hr validP f) := by
  classical
  by_cases hface : f = cut.face.face
  · subst f
    simpa [rightDegenerateFaceMap] using
      continuous_rightDegenerateSelectedFaceMap
        P cut horientation hleft hr validP
  · simpa [rightDegenerateFaceMap, hface] using
      continuous_retainedFaceMap P cut hface validP
noncomputable def rightDegeneratePreMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) :
    P.PolygonalPreRealization →
      (split P cut).PolygonalRealization
        (split_isSurfaceValid P cut validP) :=
  fun x => rightDegenerateFaceMap
    P cut horientation hleft hr validP x.1 x.2
theorem continuous_rightDegeneratePreMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) :
    Continuous (rightDegeneratePreMap
      P cut horientation hleft hr validP) := by
  apply continuous_sigma
  exact continuous_rightDegenerateFaceMap
    P cut horientation hleft hr validP
@[simp]
theorem rightDegeneratePreMap_selected
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    (z : PolygonCell (P.boundary cut.face.face).length) :
    rightDegeneratePreMap
        P cut horientation hleft hr validP
        ⟨cut.face.face, z⟩ =
      rightDegenerateSelectedFaceMap
        P cut horientation hleft hr validP z := by
  simp [rightDegeneratePreMap, rightDegenerateFaceMap]
@[simp]
theorem rightDegeneratePreMap_retained
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    {f : P.Face} (hface : f ≠ cut.face.face)
    (z : PolygonCell (P.boundary f).length) :
    rightDegeneratePreMap
        P cut horientation hleft hr validP ⟨f, z⟩ =
      retainedFaceMap P cut hface validP z := by
  simp [rightDegeneratePreMap,
    rightDegenerateFaceMap, hface]
theorem rightDegeneratePreMap_selected_side
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    (i : Fin (P.boundary cut.face.face).length)
    (t : unitInterval) :
    rightDegeneratePreMap
        P cut horientation hleft hr validP
        ⟨cut.face.face, PolygonCell.side i t⟩ =
      (split P cut).polygonalMk
        (split_isSurfaceValid P cut validP)
        ⟨rightFace P cut,
          PolygonCell.side
            (positiveRightChildSideIndex P cut horientation
              ((rightDegenerateCutSideIndex
                P cut horientation hleft hr i).addNat 1)) t⟩ := by
  rw [rightDegeneratePreMap_selected,
    rightDegenerateSelectedFaceMap_side]
theorem rightDegeneratePreMap_retained_side
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    {f : P.Face} (hface : f ≠ cut.face.face)
    (i : Fin (P.boundary f).length) (t : unitInterval) :
    rightDegeneratePreMap
        P cut horientation hleft hr validP
        ⟨f, PolygonCell.side i t⟩ =
      (split P cut).polygonalMk
        (split_isSurfaceValid P cut validP)
        ⟨oldFace P cut f,
          PolygonCell.side
            (retainedSideIndex P cut hface i) t⟩ := by
  rw [rightDegeneratePreMap_retained
      P cut horientation hleft hr validP hface,
    retainedFaceMap, retainedCellHomeomorph_side]
noncomputable def rightDegenerateMapOccurrence
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (o : P.BoundaryOccurrence) :
    (split P cut).BoundaryOccurrence := by
  classical
  rcases o with ⟨f, i⟩
  by_cases hface : f = cut.face.face
  · subst f
    exact
      ⟨rightFace P cut,
        positiveRightChildSideIndex P cut horientation
          ((rightDegenerateCutSideIndex
            P cut horientation hleft hr i).addNat 1)⟩
  · exact
      ⟨oldFace P cut f,
        retainedSideIndex P cut hface i⟩
@[simp]
theorem rightDegenerateMapOccurrence_selected
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (i : Fin (P.boundary cut.face.face).length) :
    rightDegenerateMapOccurrence
        P cut horientation hleft hr
        ⟨cut.face.face, i⟩ =
      ⟨rightFace P cut,
        positiveRightChildSideIndex P cut horientation
          ((rightDegenerateCutSideIndex
            P cut horientation hleft hr i).addNat 1)⟩ := by
  simp [rightDegenerateMapOccurrence]
@[simp]
theorem rightDegenerateMapOccurrence_retained
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    {f : P.Face} (hface : f ≠ cut.face.face)
    (i : Fin (P.boundary f).length) :
    rightDegenerateMapOccurrence
        P cut horientation hleft hr ⟨f, i⟩ =
      ⟨oldFace P cut f,
        retainedSideIndex P cut hface i⟩ := by
  simp [rightDegenerateMapOccurrence, hface]
theorem rightDegeneratePreMap_occurrenceSide
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    (o : P.BoundaryOccurrence) (t : unitInterval) :
    rightDegeneratePreMap
        P cut horientation hleft hr validP
        ((P.occurrenceSide o).point t) =
      (split P cut).polygonalMk
        (split_isSurfaceValid P cut validP)
        (((split P cut).occurrenceSide
          (rightDegenerateMapOccurrence
            P cut horientation hleft hr o)).point t) := by
  classical
  rcases o with ⟨f, i⟩
  by_cases hface : f = cut.face.face
  · subst f
    rw [rightDegenerateMapOccurrence_selected]
    simp only [occurrenceSide,
      PolygonGluing.Side.point]
    convert rightDegeneratePreMap_selected_side
      P cut horientation hleft hr validP i t using 1 <;> rfl
  · rw [rightDegenerateMapOccurrence_retained
      P cut horientation hleft hr hface i]
    simp only [occurrenceSide,
      PolygonGluing.Side.point]
    convert rightDegeneratePreMap_retained_side
      P cut horientation hleft hr validP hface i t using 1 <;> rfl
theorem rightDegenerateMapOccurrence_dart
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (o : P.BoundaryOccurrence) :
    (rightDegenerateMapOccurrence
      P cut horientation hleft hr o).dart =
      P1.castSuccDart o.dart := by
  classical
  rcases o with ⟨f, i⟩
  by_cases hface : f = cut.face.face
  · subst f
    rw [rightDegenerateMapOccurrence_selected,
      BoundaryOccurrence.dart_mk]
    rw [List.get_of_eq (split_boundary_right P cut)]
    change
      (rightBoundary P cut).get
          ⟨(rightDegenerateCutSideIndex
              P cut horientation hleft hr i).val + 1,
            by
              rw [rightBoundary_of_orientation_false
                P cut horientation]
              simp only [rightDegenerateCutSideIndex_val, retainWord, List.length_cons,
                List.length_map, Order.lt_add_one_iff, Order.add_one_le_iff]
              exact
                (rightDegenerateCutSideIndex
                  P cut horientation hleft hr i).isLt⟩ =
        P1.castSuccDart
          ((P.boundary cut.face.face)[i.val])
    rw [List.get_of_eq
      (rightBoundary_of_orientation_false
        P cut horientation)]
    change
      (.neg (freshEdge P) :: retainWord cut.right)[
          (rightDegenerateCutSideIndex
            P cut horientation hleft hr i).val + 1]'(by
              simp only [rightDegenerateCutSideIndex_val, retainWord, List.length_cons,
                List.length_map, Order.lt_add_one_iff, Order.add_one_le_iff]
              exact
                (rightDegenerateCutSideIndex
                  P cut horientation hleft hr i).isLt) =
        P1.castSuccDart
          ((P.boundary cut.face.face)[i.val])
    rw [List.getElem_cons_succ]
    change
      (List.map P1.castSuccDart cut.right)[
          (rightDegenerateCutSideIndex
            P cut horientation hleft hr i).val] =
        P1.castSuccDart
          ((P.boundary cut.face.face)[i.val])
    rw [List.getElem_map]
    exact congrArg P1.castSuccDart
      (right_get_rightDegenerateCutSideIndex
        P cut horientation hleft hr i)
  · rw [rightDegenerateMapOccurrence_retained
      P cut horientation hleft hr hface i,
      BoundaryOccurrence.dart_mk]
    rw [List.get_of_eq
      (split_boundary_old_of_ne P cut hface)]
    change
      (List.map P1.castSuccDart
        (P.boundary f))[i.val] =
          P1.castSuccDart
            ((P.boundary f)[i.val])
    rw [List.getElem_map]
@[simp]
theorem rightDegenerateMapOccurrence_edge
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (o : P.BoundaryOccurrence) :
    (rightDegenerateMapOccurrence
      P cut horientation hleft hr o).edge =
      o.edge.castSucc := by
  rw [BoundaryOccurrence.edge,
    rightDegenerateMapOccurrence_dart]
  exact P1.edgeOfDart_castSuccDart o.dart
theorem rightDegenerateMapOccurrence_injective
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length) :
    Function.Injective
      (rightDegenerateMapOccurrence
        P cut horientation hleft hr) := by
  classical
  rintro ⟨f, i⟩ ⟨g, j⟩ hmap
  by_cases hf : f = cut.face.face
  · subst f
    by_cases hg : g = cut.face.face
    · subst g
      rw [rightDegenerateMapOccurrence_selected,
        rightDegenerateMapOccurrence_selected] at hmap
      have hval := congrArg
        (fun o : (split P cut).BoundaryOccurrence =>
          o.2.val) hmap
      have hindex :
          rightDegenerateCutSideIndex
              P cut horientation hleft hr i =
            rightDegenerateCutSideIndex
              P cut horientation hleft hr j := by
        apply Fin.ext
        simpa [positiveRightChildSideIndex] using hval
      have hij :=
        rightDegenerateCutSideIndex_injective
          P cut horientation hleft hr hindex
      subst j
      rfl
    · rw [rightDegenerateMapOccurrence_selected,
        rightDegenerateMapOccurrence_retained
          P cut horientation hleft hr hg j] at hmap
      exact (oldFace_ne_rightFace P cut g
        (congrArg Sigma.fst hmap).symm).elim
  · by_cases hg : g = cut.face.face
    · subst g
      rw [rightDegenerateMapOccurrence_retained
          P cut horientation hleft hr hf i,
        rightDegenerateMapOccurrence_selected] at hmap
      exact (oldFace_ne_rightFace P cut f
        (congrArg Sigma.fst hmap)).elim
    · rw [rightDegenerateMapOccurrence_retained
          P cut horientation hleft hr hf i,
        rightDegenerateMapOccurrence_retained
          P cut horientation hleft hr hg j] at hmap
      have hface : f = g :=
        oldFace_injective P cut
          (congrArg Sigma.fst hmap)
      subst g
      have hval := congrArg
        (fun o : (split P cut).BoundaryOccurrence =>
          o.2.val) hmap
      have hij : i = j := by
        apply Fin.ext
        simpa [retainedSideIndex] using hval
      subst j
      rfl
noncomputable def rightDegenerateMapPairing
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (pairing : P.BoundaryPairing) :
    (split P cut).BoundaryPairing where
  source :=
    rightDegenerateMapOccurrence
      P cut horientation hleft hr pairing.source
  target :=
    rightDegenerateMapOccurrence
      P cut horientation hleft hr pairing.target
  source_ne_target := by
    intro h
    exact pairing.source_ne_target
      (rightDegenerateMapOccurrence_injective
        P cut horientation hleft hr h)
  source_not_boundary := by
    rw [rightDegenerateMapOccurrence_edge]
    intro hboundary
    apply pairing.source_not_boundary
    unfold IsBoundaryEdge at hboundary ⊢
    rw [edgeMultiplicity_split_castSucc P cut]
    exact hboundary
  target_not_boundary := by
    rw [rightDegenerateMapOccurrence_edge]
    intro hboundary
    apply pairing.target_not_boundary
    unfold IsBoundaryEdge at hboundary ⊢
    rw [edgeMultiplicity_split_castSucc P cut]
    exact hboundary
  direction := pairing.direction
  compatible := by
    cases hdirection : pairing.direction with
    | same =>
        have hcompatible := pairing.compatible
        rw [hdirection] at hcompatible
        change
          (rightDegenerateMapOccurrence
            P cut horientation hleft hr pairing.target).dart =
          (rightDegenerateMapOccurrence
            P cut horientation hleft hr pairing.source).dart
        rw [rightDegenerateMapOccurrence_dart,
          rightDegenerateMapOccurrence_dart]
        exact congrArg P1.castSuccDart hcompatible
    | opposite =>
        have hcompatible := pairing.compatible
        rw [hdirection] at hcompatible
        change
          (rightDegenerateMapOccurrence
            P cut horientation hleft hr pairing.target).dart =
          (rightDegenerateMapOccurrence
            P cut horientation hleft hr pairing.source).dart.flip
        rw [rightDegenerateMapOccurrence_dart,
          rightDegenerateMapOccurrence_dart]
        change
          P1.castSuccDart pairing.target.dart =
            (P1.castSuccDart pairing.source.dart).flip
        rw [← P2.castSuccDart_flip]
        exact congrArg P1.castSuccDart hcompatible
theorem rightDegeneratePreMap_pairing_eq
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    (pairing : P.BoundaryPairing) (t : unitInterval) :
    rightDegeneratePreMap
        P cut horientation hleft hr validP
        (pairing.identification.source.point t) =
      rightDegeneratePreMap
        P cut horientation hleft hr validP
        (pairing.identification.target.point
          (pairing.identification.parameter t)) := by
  rw [BoundaryPairing.identification_source,
    BoundaryPairing.identification_target,
    rightDegeneratePreMap_occurrenceSide,
    rightDegeneratePreMap_occurrenceSide]
  simpa [rightDegenerateMapPairing,
      PolygonGluing.Identification.parameter] using
    (split P cut).polygonalMk_pairing_eq
      (split_isSurfaceValid P cut validP)
      (rightDegenerateMapPairing
        P cut horientation hleft hr pairing) t
theorem rightDegeneratePreMap_respects
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    {x y : P.PolygonalPreRealization}
    (hxy : P.PolygonalGluingRel validP x y) :
    rightDegeneratePreMap
        P cut horientation hleft hr validP x =
      rightDegeneratePreMap
        P cut horientation hleft hr validP y := by
  change Relation.EqvGen
    (PolygonGluing.Generator
      (P.polygonalIdentifications validP)) x y at hxy
  induction hxy with
  | rel _ _ hgenerator =>
      cases hgenerator with
      | glue identification hmem t =>
          rcases hmem with ⟨pairing, rfl⟩
          exact rightDegeneratePreMap_pairing_eq
            P cut horientation hleft hr validP pairing t
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ =>
      exact ih₁.trans ih₂
noncomputable def rightDegenerateChildGluingInvMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) :
    DiskSquare.ParamChildGluing cut.left.length cut.right.length →
      P.PolygonalRealization validP :=
  fun q =>
    P.polygonalMk validP
      ⟨cut.face.face,
        (rightDegenerateSelectedCellHomeomorph
          P cut horientation hleft hr).symm q⟩
theorem continuous_rightDegenerateChildGluingInvMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) :
    Continuous (rightDegenerateChildGluingInvMap
      P cut horientation hleft hr validP) :=
  (P.continuous_polygonalMk validP).comp
    (continuous_sigmaMk.comp
      (rightDegenerateSelectedCellHomeomorph
        P cut horientation hleft hr).symm.continuous)
@[simp]
theorem rightDegenerateChildGluingInvMap_selectedCell
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    (z : PolygonCell (P.boundary cut.face.face).length) :
    rightDegenerateChildGluingInvMap
        P cut horientation hleft hr validP
        (rightDegenerateSelectedCellHomeomorph
          P cut horientation hleft hr z) =
      P.polygonalMk validP ⟨cut.face.face, z⟩ := by
  simp [rightDegenerateChildGluingInvMap]
noncomputable def rightDegenerateSelectedChildInvFaceMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) :
    PolygonCell
        ((split P cut).boundary
          (oldFace P cut cut.face.face)).length →
      P.PolygonalRealization validP :=
  rightDegenerateChildGluingInvMap
      P cut horientation hleft hr validP ∘
    positiveSelectedChildToGluing P cut horientation
theorem continuous_rightDegenerateSelectedChildInvFaceMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) :
    Continuous (rightDegenerateSelectedChildInvFaceMap
      P cut horientation hleft hr validP) :=
  (continuous_rightDegenerateChildGluingInvMap
      P cut horientation hleft hr validP).comp
    (continuous_positiveSelectedChildToGluing
      P cut horientation)
noncomputable def rightDegenerateRightChildInvFaceMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) :
    PolygonCell
        ((split P cut).boundary (rightFace P cut)).length →
      P.PolygonalRealization validP :=
  rightDegenerateChildGluingInvMap
      P cut horientation hleft hr validP ∘
    positiveRightChildToGluing P cut horientation
theorem continuous_rightDegenerateRightChildInvFaceMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) :
    Continuous (rightDegenerateRightChildInvFaceMap
      P cut horientation hleft hr validP) :=
  (continuous_rightDegenerateChildGluingInvMap
      P cut horientation hleft hr validP).comp
    (continuous_positiveRightChildToGluing
      P cut horientation)
noncomputable def rightDegenerateOldInvFaceMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) (f : P.Face) :
    PolygonCell
        ((split P cut).boundary (oldFace P cut f)).length →
      P.PolygonalRealization validP := by
  classical
  by_cases hface : f = cut.face.face
  · subst f
    exact rightDegenerateSelectedChildInvFaceMap
      P cut horientation hleft hr validP
  · exact retainedInvFaceMap P cut hface validP
theorem continuous_rightDegenerateOldInvFaceMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) (f : P.Face) :
    Continuous (rightDegenerateOldInvFaceMap
      P cut horientation hleft hr validP f) := by
  classical
  by_cases hface : f = cut.face.face
  · subst f
    simpa [rightDegenerateOldInvFaceMap] using
      continuous_rightDegenerateSelectedChildInvFaceMap
        P cut horientation hleft hr validP
  · simpa [rightDegenerateOldInvFaceMap, hface] using
      continuous_retainedInvFaceMap P cut hface validP
noncomputable def rightDegenerateIndexedInvFaceMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    (j : Fin (P.faces.length + 1)) :
    PolygonCell
        ((split P cut).boundary (faceEquiv P cut j)).length →
      P.PolygonalRealization validP :=
  Fin.lastCases
    (rightDegenerateRightChildInvFaceMap
      P cut horientation hleft hr validP)
    (fun f =>
      rightDegenerateOldInvFaceMap
        P cut horientation hleft hr validP f)
    j
@[simp]
theorem rightDegenerateIndexedInvFaceMap_last
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) :
    rightDegenerateIndexedInvFaceMap
        P cut horientation hleft hr validP (Fin.last P.faces.length) =
      rightDegenerateRightChildInvFaceMap
        P cut horientation hleft hr validP :=
  Fin.lastCases_last
@[simp]
theorem rightDegenerateIndexedInvFaceMap_castSucc
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) (f : P.Face) :
    rightDegenerateIndexedInvFaceMap
        P cut horientation hleft hr validP f.castSucc =
      rightDegenerateOldInvFaceMap
        P cut horientation hleft hr validP f :=
  Fin.lastCases_castSucc f
theorem continuous_rightDegenerateIndexedInvFaceMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    (j : Fin (P.faces.length + 1)) :
    Continuous (rightDegenerateIndexedInvFaceMap
      P cut horientation hleft hr validP j) := by
  induction j using Fin.lastCases with
  | last =>
      rw [rightDegenerateIndexedInvFaceMap_last]
      exact continuous_rightDegenerateRightChildInvFaceMap
        P cut horientation hleft hr validP
  | cast f =>
      rw [rightDegenerateIndexedInvFaceMap_castSucc]
      exact continuous_rightDegenerateOldInvFaceMap
        P cut horientation hleft hr validP f
noncomputable def rightDegenerateInvFaceMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    (q : (split P cut).Face) :
    PolygonCell ((split P cut).boundary q).length →
      P.PolygonalRealization validP := by
  let j := (faceEquiv P cut).symm q
  have hq : faceEquiv P cut j = q :=
    (faceEquiv P cut).apply_symm_apply q
  exact hq ▸ rightDegenerateIndexedInvFaceMap
    P cut horientation hleft hr validP j
theorem continuous_rightDegenerateInvFaceMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    (q : (split P cut).Face) :
    Continuous (rightDegenerateInvFaceMap
      P cut horientation hleft hr validP q) := by
  let j := (faceEquiv P cut).symm q
  have hq : faceEquiv P cut j = q :=
    (faceEquiv P cut).apply_symm_apply q
  change Continuous (hq ▸ rightDegenerateIndexedInvFaceMap
    P cut horientation hleft hr validP j)
  cases hq
  exact continuous_rightDegenerateIndexedInvFaceMap
    P cut horientation hleft hr validP j
@[simp]
theorem rightDegenerateInvFaceMap_oldFace
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) (f : P.Face) :
    rightDegenerateInvFaceMap P cut horientation hleft hr validP
        (oldFace P cut f) =
      rightDegenerateOldInvFaceMap
        P cut horientation hleft hr validP f := by
  unfold rightDegenerateInvFaceMap
  dsimp only
  have hj :
      (faceEquiv P cut).symm (oldFace P cut f) = f.castSucc :=
    (faceEquiv P cut).symm_apply_eq.mpr rfl
  cases hj
  exact rightDegenerateIndexedInvFaceMap_castSucc
    P cut horientation hleft hr validP f
@[simp]
theorem rightDegenerateInvFaceMap_rightFace
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) :
    rightDegenerateInvFaceMap P cut horientation hleft hr validP
        (rightFace P cut) =
      rightDegenerateRightChildInvFaceMap
        P cut horientation hleft hr validP := by
  unfold rightDegenerateInvFaceMap
  dsimp only
  have hj :
      (faceEquiv P cut).symm (rightFace P cut) =
        Fin.last P.faces.length :=
    (faceEquiv P cut).symm_apply_eq.mpr rfl
  cases hj
  exact rightDegenerateIndexedInvFaceMap_last
    P cut horientation hleft hr validP
noncomputable def rightDegenerateInvPreMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) :
    (split P cut).PolygonalPreRealization →
      P.PolygonalRealization validP :=
  fun x => rightDegenerateInvFaceMap
    P cut horientation hleft hr validP x.1 x.2
theorem continuous_rightDegenerateInvPreMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) :
    Continuous (rightDegenerateInvPreMap
      P cut horientation hleft hr validP) := by
  apply continuous_sigma
  exact continuous_rightDegenerateInvFaceMap
    P cut horientation hleft hr validP
@[simp]
theorem rightDegenerateInvPreMap_oldFace
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) (f : P.Face)
    (z : PolygonCell
      ((split P cut).boundary (oldFace P cut f)).length) :
    rightDegenerateInvPreMap P cut horientation hleft hr validP
        ⟨oldFace P cut f, z⟩ =
      rightDegenerateOldInvFaceMap
        P cut horientation hleft hr validP f z := by
  simp [rightDegenerateInvPreMap]
@[simp]
theorem rightDegenerateInvPreMap_rightFace
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    (z : PolygonCell
      ((split P cut).boundary (rightFace P cut)).length) :
    rightDegenerateInvPreMap P cut horientation hleft hr validP
        ⟨rightFace P cut, z⟩ =
      rightDegenerateRightChildInvFaceMap
        P cut horientation hleft hr validP z := by
  simp [rightDegenerateInvPreMap]
@[simp]
theorem rightDegenerateOldInvFaceMap_selected
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) :
    rightDegenerateOldInvFaceMap
        P cut horientation hleft hr validP cut.face.face =
      rightDegenerateSelectedChildInvFaceMap
        P cut horientation hleft hr validP := by
  simp [rightDegenerateOldInvFaceMap]
@[simp]
theorem rightDegenerateOldInvFaceMap_retained
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    {f : P.Face} (hface : f ≠ cut.face.face) :
    rightDegenerateOldInvFaceMap
        P cut horientation hleft hr validP f =
      retainedInvFaceMap P cut hface validP := by
  simp [rightDegenerateOldInvFaceMap, hface]
@[simp]
theorem rightDegenerateSelectedChildInvFaceMap_apply
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    (z : PolygonCell (cut.left.length + 1)) :
    rightDegenerateSelectedChildInvFaceMap
        P cut horientation hleft hr validP
        (positiveSelectedChildCellHomeomorph
          P cut horientation z) =
      rightDegenerateChildGluingInvMap
        P cut horientation hleft hr validP
        (@Quotient.mk''
          (DiskSquare.ChildPair cut.left.length cut.right.length)
          (DiskSquare.paramChildSeamSetoid
            cut.left.length cut.right.length)
          (.inl z)) := by
  simp [rightDegenerateSelectedChildInvFaceMap, Function.comp_apply]
@[simp]
theorem rightDegenerateRightChildInvFaceMap_apply
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    (z : PolygonCell (cut.right.length + 1)) :
    rightDegenerateRightChildInvFaceMap
        P cut horientation hleft hr validP
        (positiveRightChildCellHomeomorph
          P cut horientation z) =
      rightDegenerateChildGluingInvMap
        P cut horientation hleft hr validP
        (@Quotient.mk''
          (DiskSquare.ChildPair cut.left.length cut.right.length)
          (DiskSquare.paramChildSeamSetoid
            cut.left.length cut.right.length)
          (.inr z)) := by
  simp [rightDegenerateRightChildInvFaceMap, Function.comp_apply]
theorem rightDegenerateInvPreMap_retained_apply
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    {f : P.Face} (hface : f ≠ cut.face.face)
    (z : PolygonCell (P.boundary f).length) :
    rightDegenerateInvPreMap P cut horientation hleft hr validP
        ⟨oldFace P cut f,
          retainedCellHomeomorph P cut hface z⟩ =
      P.polygonalMk validP ⟨f, z⟩ := by
  rw [rightDegenerateInvPreMap_oldFace,
    rightDegenerateOldInvFaceMap_retained
      P cut horientation hleft hr validP hface,
    retainedInvFaceMap_apply]
theorem rightDegenerateInvPreMap_selectedChild_apply
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    (z : PolygonCell (cut.left.length + 1)) :
    rightDegenerateInvPreMap P cut horientation hleft hr validP
        ⟨oldFace P cut cut.face.face,
          positiveSelectedChildCellHomeomorph
            P cut horientation z⟩ =
      rightDegenerateChildGluingInvMap
        P cut horientation hleft hr validP
        (@Quotient.mk''
          (DiskSquare.ChildPair cut.left.length cut.right.length)
          (DiskSquare.paramChildSeamSetoid
            cut.left.length cut.right.length)
          (.inl z)) := by
  rw [rightDegenerateInvPreMap_oldFace,
    rightDegenerateOldInvFaceMap_selected,
    rightDegenerateSelectedChildInvFaceMap_apply]
theorem rightDegenerateInvPreMap_rightChild_apply
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    (z : PolygonCell (cut.right.length + 1)) :
    rightDegenerateInvPreMap P cut horientation hleft hr validP
        ⟨rightFace P cut,
          positiveRightChildCellHomeomorph
            P cut horientation z⟩ =
      rightDegenerateChildGluingInvMap
        P cut horientation hleft hr validP
        (@Quotient.mk''
          (DiskSquare.ChildPair cut.left.length cut.right.length)
          (DiskSquare.paramChildSeamSetoid
            cut.left.length cut.right.length)
          (.inr z)) := by
  rw [rightDegenerateInvPreMap_rightFace,
    rightDegenerateRightChildInvFaceMap_apply]
theorem rightDegenerateInvPreMap_fresh_seam
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) (t : unitInterval) :
    rightDegenerateInvPreMap P cut horientation hleft hr validP
        ⟨oldFace P cut cut.face.face,
          positiveSelectedChildCellHomeomorph P cut horientation
            (PolygonCell.side (Fin.last cut.left.length) t)⟩ =
      rightDegenerateInvPreMap P cut horientation hleft hr validP
        ⟨rightFace P cut,
          positiveRightChildCellHomeomorph P cut horientation
            (PolygonCell.side (0 : Fin (cut.right.length + 1))
              (unitInterval.symm t))⟩ := by
  rw [rightDegenerateInvPreMap_selectedChild_apply,
    rightDegenerateInvPreMap_rightChild_apply]
  apply congrArg
    (rightDegenerateChildGluingInvMap
      P cut horientation hleft hr validP)
  apply Quotient.sound
  exact Relation.EqvGen.rel _ _
    (DiskSquare.ParamChildSeamGenerator.glue t)
theorem rightDegenerateInvPreMap_mapOccurrence_side
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    (o : P.BoundaryOccurrence) (t : unitInterval) :
    rightDegenerateInvPreMap P cut horientation hleft hr validP
        (((split P cut).occurrenceSide
          (rightDegenerateMapOccurrence
            P cut horientation hleft hr o)).point t) =
      P.polygonalMk validP ((P.occurrenceSide o).point t) := by
  classical
  rcases o with ⟨f, i⟩
  by_cases hface : f = cut.face.face
  · subst f
    rw [rightDegenerateMapOccurrence_selected]
    change
      rightDegenerateInvPreMap P cut horientation hleft hr validP
          ⟨rightFace P cut,
            PolygonCell.side
              (positiveRightChildSideIndex P cut horientation
                ((rightDegenerateCutSideIndex
                  P cut horientation hleft hr i).addNat 1)) t⟩ =
        P.polygonalMk validP
          ⟨cut.face.face, PolygonCell.side i t⟩
    rw [← positiveRightChildCellHomeomorph_side
        P cut horientation
        ((rightDegenerateCutSideIndex
          P cut horientation hleft hr i).addNat 1) t,
      rightDegenerateInvPreMap_rightChild_apply,
      ← rightDegenerateSelectedCellHomeomorph_side
        P cut horientation hleft hr i t,
      rightDegenerateChildGluingInvMap_selectedCell]
  · rw [rightDegenerateMapOccurrence_retained
        P cut horientation hleft hr hface i]
    change
      rightDegenerateInvPreMap P cut horientation hleft hr validP
          ⟨oldFace P cut f,
            PolygonCell.side (retainedSideIndex P cut hface i) t⟩ =
        P.polygonalMk validP ⟨f, PolygonCell.side i t⟩
    rw [← retainedCellHomeomorph_side P cut hface i t,
      rightDegenerateInvPreMap_retained_apply]
theorem exists_rightDegenerateMapOccurrence_eq_of_edge_castSucc
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (q : (split P cut).BoundaryOccurrence) (e : P.Edge)
    (hedge : q.edge = e.castSucc) :
    ∃ o : P.BoundaryOccurrence,
      rightDegenerateMapOccurrence
        P cut horientation hleft hr o = q := by
  classical
  rcases q with ⟨qf, j⟩
  rcases face_cases P cut qf with ⟨f, rfl⟩ | rfl
  · by_cases hface : f = cut.face.face
    · subst f
      have hjval : j.val = cut.left.length := by
        have hlen :=
          positive_split_boundary_selected_length
            P cut horientation
        have hjlt := j.isLt
        have hzero := leftLength_eq_zero hleft
        omega
      have hqfresh :
          (show (split P cut).BoundaryOccurrence from
            ⟨oldFace P cut cut.face.face, j⟩) =
            positiveSelectedFreshOccurrence
              P cut horientation := by
        apply Sigma.ext
        · rfl
        · apply heq_of_eq
          apply Fin.ext
          exact hjval
      have hqedge := congrArg BoundaryOccurrence.edge hqfresh
      rw [positiveSelectedFreshOccurrence_edge] at hqedge
      have hbad : e.castSucc = freshEdge P :=
        hedge.symm.trans hqedge
      exact (P1.firstSubedge_ne_freshEdge e hbad).elim
    · let i : Fin (P.boundary f).length :=
        ⟨j.val, by
          rw [← split_boundary_old_length_of_ne P cut hface]
          exact j.isLt⟩
      refine ⟨⟨f, i⟩, ?_⟩
      rw [rightDegenerateMapOccurrence_retained
        P cut horientation hleft hr hface i]
      apply Sigma.ext
      · rfl
      · apply heq_of_eq
        apply Fin.ext
        rfl
  · by_cases hj : j.val = 0
    · have hqfresh :
          (show (split P cut).BoundaryOccurrence from
            ⟨rightFace P cut, j⟩) =
            positiveRightFreshOccurrence P cut horientation := by
        apply Sigma.ext
        · rfl
        · apply heq_of_eq
          apply Fin.ext
          exact hj
      have hqedge := congrArg BoundaryOccurrence.edge hqfresh
      rw [positiveRightFreshOccurrence_edge] at hqedge
      have hbad : e.castSucc = freshEdge P :=
        hedge.symm.trans hqedge
      exact (P1.firstSubedge_ne_freshEdge e hbad).elim
    · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj
      let rightIndex : Fin cut.right.length :=
        ⟨j.val - 1, by
          have hlen :=
            positive_split_boundary_right_length
              P cut horientation
          have hjlt := j.isLt
          omega⟩
      obtain ⟨i, hi⟩ :=
        rightDegenerateCutSideIndex_surjective
          P cut horientation hleft hr rightIndex
      refine ⟨⟨cut.face.face, i⟩, ?_⟩
      rw [rightDegenerateMapOccurrence_selected]
      apply Sigma.ext
      · rfl
      · apply heq_of_eq
        apply Fin.ext
        simp only [positiveRightChildSideIndex,
          Fin.val_addNat]
        rw [hi]
        simp only [rightIndex]
        omega
theorem exists_rightDegenerateMapPairing_eq_of_source_edge_castSucc
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    (q : (split P cut).BoundaryPairing) (e : P.Edge)
    (hsourceEdge : q.source.edge = e.castSucc) :
    ∃ r : P.BoundaryPairing,
      rightDegenerateMapPairing
        P cut horientation hleft hr r = q := by
  have htargetEdge : q.target.edge = e.castSucc :=
    (targetPairing_edge_eq_source_edge q).trans hsourceEdge
  obtain ⟨source, hsource⟩ :=
    exists_rightDegenerateMapOccurrence_eq_of_edge_castSucc
      P cut horientation hleft hr q.source e hsourceEdge
  obtain ⟨target, htarget⟩ :=
    exists_rightDegenerateMapOccurrence_eq_of_edge_castSucc
      P cut horientation hleft hr q.target e htargetEdge
  have hsourceOldEdge : source.edge = e := by
    have hmapEdge :=
      congrArg BoundaryOccurrence.edge hsource
    rw [rightDegenerateMapOccurrence_edge, hsourceEdge] at hmapEdge
    exact Fin.castSucc_injective P.edgeCount hmapEdge
  have htargetOldEdge : target.edge = e := by
    have hmapEdge :=
      congrArg BoundaryOccurrence.edge htarget
    rw [rightDegenerateMapOccurrence_edge, htargetEdge] at hmapEdge
    exact Fin.castSucc_injective P.edgeCount hmapEdge
  have heInternal : ¬P.IsBoundaryEdge e := by
    intro heBoundary
    apply q.source_not_boundary
    unfold IsBoundaryEdge at heBoundary ⊢
    rw [hsourceEdge]
    exact
      (edgeMultiplicity_split_castSucc P cut e).symm.trans
        heBoundary
  have hsourceInternal : ¬P.IsBoundaryEdge source.edge := by
    rw [hsourceOldEdge]
    exact heInternal
  obtain ⟨r, hrsource⟩ :=
    validP.exists_pairing_source source hsourceInternal
  obtain ⟨_partner, _hpartner, hunique⟩ :=
    validP.exists_unique_partner source hsourceInternal
  have hsourceneTarget : source ≠ target := by
    intro heq
    apply q.source_ne_target
    calc
      q.source =
          rightDegenerateMapOccurrence
            P cut horientation hleft hr source :=
        hsource.symm
      _ = rightDegenerateMapOccurrence
            P cut horientation hleft hr target :=
        congrArg
          (rightDegenerateMapOccurrence
            P cut horientation hleft hr) heq
      _ = q.target := htarget
  have hrcondition :
      source ≠ r.target ∧ r.target.edge = source.edge := by
    constructor
    · intro heq
      exact r.source_ne_target (hrsource.trans heq)
    · calc
        r.target.edge = r.source.edge :=
          targetPairing_edge_eq_source_edge r
        _ = source.edge :=
          congrArg BoundaryOccurrence.edge hrsource
  have htcondition :
      source ≠ target ∧ target.edge = source.edge :=
    ⟨hsourceneTarget,
      htargetOldEdge.trans hsourceOldEdge.symm⟩
  have hrtarget : r.target = target :=
    (hunique r.target hrcondition).trans
      (hunique target htcondition).symm
  have hmapSource :
      (rightDegenerateMapPairing
        P cut horientation hleft hr r).source = q.source := by
    change
      rightDegenerateMapOccurrence
          P cut horientation hleft hr r.source = q.source
    rw [hrsource, hsource]
  have hmapTarget :
      (rightDegenerateMapPairing
        P cut horientation hleft hr r).target = q.target := by
    change
      rightDegenerateMapOccurrence
          P cut horientation hleft hr r.target = q.target
    rw [hrtarget, htarget]
  have hmapDirection :
      (rightDegenerateMapPairing
        P cut horientation hleft hr r).direction = q.direction :=
    targetPairing_direction_eq_of_source_target_eq
      (rightDegenerateMapPairing
        P cut horientation hleft hr r) q
      hmapSource hmapTarget
  exact ⟨r,
    targetPairing_eq_of_source_target_direction_eq
      (rightDegenerateMapPairing
        P cut horientation hleft hr r) q
      hmapSource hmapTarget hmapDirection⟩
theorem rightDegenerateInvPreMap_fresh_occurrence_seam
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) (t : unitInterval) :
    rightDegenerateInvPreMap P cut horientation hleft hr validP
        (((split P cut).occurrenceSide
          (positiveSelectedFreshOccurrence
            P cut horientation)).point t) =
      rightDegenerateInvPreMap P cut horientation hleft hr validP
        (((split P cut).occurrenceSide
          (positiveRightFreshOccurrence
            P cut horientation)).point
              (unitInterval.symm t)) := by
  rw [← positiveChildPairPreMap_fresh_inl
      P cut horientation t,
    ← positiveChildPairPreMap_fresh_inr
      P cut horientation (unitInterval.symm t)]
  exact rightDegenerateInvPreMap_fresh_seam
    P cut horientation hleft hr validP t
theorem rightDegenerateInvPreMap_pairing_eq
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    (q : (split P cut).BoundaryPairing) (t : unitInterval) :
    rightDegenerateInvPreMap P cut horientation hleft hr validP
        (q.identification.source.point t) =
      rightDegenerateInvPreMap P cut horientation hleft hr validP
        (q.identification.target.point
          (q.identification.parameter t)) := by
  let edge : Fin (P.edgeCount + 1) := q.source.edge
  have hsourceEdge : q.source.edge = edge := rfl
  refine Fin.lastCases
    (motive := fun edge : Fin (P.edgeCount + 1) =>
      q.source.edge = edge →
        rightDegenerateInvPreMap
            P cut horientation hleft hr validP
            (q.identification.source.point t) =
          rightDegenerateInvPreMap
            P cut horientation hleft hr validP
            (q.identification.target.point
              (q.identification.parameter t)))
    ?_ (fun e hedge ↦ ?_) edge hsourceEdge
  · intro hedge
    have hfresh : q.source.edge = freshEdge P := by
      simpa only [freshEdge, P1.freshEdge] using hedge
    have htargetFresh : q.target.edge = freshEdge P :=
      (targetPairing_edge_eq_source_edge q).trans hfresh
    rcases positiveFreshOccurrence_cases
        P cut horientation validP q.source hfresh with
      hsourceSelected | hsourceRight
    · rcases positiveFreshOccurrence_cases
          P cut horientation validP q.target htargetFresh with
        htargetSelected | htargetRight
      · exact (q.source_ne_target
          (hsourceSelected.trans htargetSelected.symm)).elim
      · have hdirection : q.direction = .opposite := by
          cases hdirection : q.direction with
          | same =>
              have hcompatible := q.compatible
              rw [hdirection, hsourceSelected, htargetRight,
                positiveRightFreshOccurrence_dart,
                positiveSelectedFreshOccurrence_dart] at hcompatible
              cases hcompatible
          | opposite => rfl
        rw [BoundaryPairing.identification_source,
          BoundaryPairing.identification_target]
        simpa [hsourceSelected, htargetRight, hdirection,
            PolygonGluing.Identification.parameter,
            PolygonGluing.ParameterDirection.homeomorph_opposite_apply] using
          rightDegenerateInvPreMap_fresh_occurrence_seam
            P cut horientation hleft hr validP t
    · rcases positiveFreshOccurrence_cases
          P cut horientation validP q.target htargetFresh with
        htargetSelected | htargetRight
      · have hdirection : q.direction = .opposite := by
          cases hdirection : q.direction with
          | same =>
              have hcompatible := q.compatible
              rw [hdirection, hsourceRight, htargetSelected,
                positiveSelectedFreshOccurrence_dart,
                positiveRightFreshOccurrence_dart] at hcompatible
              cases hcompatible
          | opposite => rfl
        rw [BoundaryPairing.identification_source,
          BoundaryPairing.identification_target]
        simpa [hsourceRight, htargetSelected, hdirection,
            PolygonGluing.Identification.parameter,
            PolygonGluing.ParameterDirection.homeomorph_opposite_apply] using
          (rightDegenerateInvPreMap_fresh_occurrence_seam
            P cut horientation hleft hr validP
            (unitInterval.symm t)).symm
      · exact (q.source_ne_target
          (hsourceRight.trans htargetRight.symm)).elim
  · obtain ⟨r, hrPairing⟩ :=
      exists_rightDegenerateMapPairing_eq_of_source_edge_castSucc
        P cut horientation hleft hr validP q e hedge
    rw [← hrPairing, BoundaryPairing.identification_source,
      BoundaryPairing.identification_target]
    change
      rightDegenerateInvPreMap
          P cut horientation hleft hr validP
          (((split P cut).occurrenceSide
            (rightDegenerateMapOccurrence
              P cut horientation hleft hr r.source)).point t) =
        rightDegenerateInvPreMap
          P cut horientation hleft hr validP
          (((split P cut).occurrenceSide
            (rightDegenerateMapOccurrence
              P cut horientation hleft hr r.target)).point
            ((rightDegenerateMapPairing
              P cut horientation hleft hr r).identification.parameter t))
    rw [rightDegenerateInvPreMap_mapOccurrence_side,
      rightDegenerateInvPreMap_mapOccurrence_side]
    simpa [rightDegenerateMapPairing,
        PolygonGluing.Identification.parameter] using
      P.polygonalMk_pairing_eq validP r t
theorem rightDegenerateInvPreMap_respects
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    {x y : (split P cut).PolygonalPreRealization}
    (hxy :
      (split P cut).PolygonalGluingRel
        (split_isSurfaceValid P cut validP) x y) :
    rightDegenerateInvPreMap P cut horientation hleft hr validP x =
      rightDegenerateInvPreMap
        P cut horientation hleft hr validP y := by
  change Relation.EqvGen
    (PolygonGluing.Generator
      ((split P cut).polygonalIdentifications
        (split_isSurfaceValid P cut validP))) x y at hxy
  induction hxy with
  | rel _ _ hgenerator =>
      cases hgenerator with
      | glue identification hmem t =>
          rcases hmem with ⟨pairing, rfl⟩
          exact rightDegenerateInvPreMap_pairing_eq
            P cut horientation hleft hr validP pairing t
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
noncomputable def rightDegenerateRealizationMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) :
    P.PolygonalRealization validP →
      (split P cut).PolygonalRealization
        (split_isSurfaceValid P cut validP) :=
  Quotient.lift
    (rightDegeneratePreMap
      P cut horientation hleft hr validP)
    (fun _ _ hxy =>
      rightDegeneratePreMap_respects
        P cut horientation hleft hr validP hxy)
noncomputable def rightDegenerateRealizationInvMap
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) :
    (split P cut).PolygonalRealization
        (split_isSurfaceValid P cut validP) →
      P.PolygonalRealization validP :=
  Quotient.lift
    (rightDegenerateInvPreMap
      P cut horientation hleft hr validP)
    (fun _ _ hxy =>
      rightDegenerateInvPreMap_respects
        P cut horientation hleft hr validP hxy)
@[simp]
theorem rightDegenerateRealizationMap_polygonalMk
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    (x : P.PolygonalPreRealization) :
    rightDegenerateRealizationMap
        P cut horientation hleft hr validP
        (P.polygonalMk validP x) =
      rightDegeneratePreMap
        P cut horientation hleft hr validP x :=
  rfl
@[simp]
theorem rightDegenerateRealizationInvMap_polygonalMk
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    (y : (split P cut).PolygonalPreRealization) :
    rightDegenerateRealizationInvMap
        P cut horientation hleft hr validP
        ((split P cut).polygonalMk
          (split_isSurfaceValid P cut validP) y) =
      rightDegenerateInvPreMap
        P cut horientation hleft hr validP y :=
  rfl
theorem rightDegenerateRealizationInvMap_childGluing
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    (q : DiskSquare.ParamChildGluing
      cut.left.length cut.right.length) :
    rightDegenerateRealizationInvMap
        P cut horientation hleft hr validP
        (positiveChildGluingMap
          P cut horientation validP q) =
      rightDegenerateChildGluingInvMap
        P cut horientation hleft hr validP q := by
  induction q using Quotient.inductionOn'
  case _ x =>
    cases x with
    | inl z =>
        rw [positiveChildGluingMap_mk]
        change
          rightDegenerateInvPreMap
              P cut horientation hleft hr validP
              ⟨oldFace P cut cut.face.face,
                positiveSelectedChildCellHomeomorph
                  P cut horientation z⟩ =
            rightDegenerateChildGluingInvMap
              P cut horientation hleft hr validP
              (@Quotient.mk''
                (DiskSquare.ChildPair
                  cut.left.length cut.right.length)
                (DiskSquare.paramChildSeamSetoid
                  cut.left.length cut.right.length)
                (.inl z))
        exact rightDegenerateInvPreMap_selectedChild_apply
          P cut horientation hleft hr validP z
    | inr z =>
        rw [positiveChildGluingMap_mk]
        change
          rightDegenerateInvPreMap
              P cut horientation hleft hr validP
              ⟨rightFace P cut,
                positiveRightChildCellHomeomorph
                  P cut horientation z⟩ =
            rightDegenerateChildGluingInvMap
              P cut horientation hleft hr validP
              (@Quotient.mk''
                (DiskSquare.ChildPair
                  cut.left.length cut.right.length)
                (DiskSquare.paramChildSeamSetoid
                  cut.left.length cut.right.length)
                (.inr z))
        exact rightDegenerateInvPreMap_rightChild_apply
          P cut horientation hleft hr validP z
theorem rightDegenerateRealizationMap_childGluingInv
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    (q : DiskSquare.ParamChildGluing
      cut.left.length cut.right.length) :
    rightDegenerateRealizationMap
        P cut horientation hleft hr validP
        (rightDegenerateChildGluingInvMap
          P cut horientation hleft hr validP q) =
      positiveChildGluingMap P cut horientation validP q := by
  rw [rightDegenerateChildGluingInvMap,
    rightDegenerateRealizationMap_polygonalMk,
    rightDegeneratePreMap_selected]
  simp [rightDegenerateSelectedFaceMap, Function.comp_apply]
theorem rightDegenerateRealization_left_inverse_mk
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    (x : P.PolygonalPreRealization) :
    rightDegenerateRealizationInvMap
        P cut horientation hleft hr validP
        (rightDegeneratePreMap
          P cut horientation hleft hr validP x) =
      P.polygonalMk validP x := by
  rcases x with ⟨f, z⟩
  by_cases hface : f = cut.face.face
  · subst f
    rw [rightDegeneratePreMap_selected]
    change
      rightDegenerateRealizationInvMap
          P cut horientation hleft hr validP
          (positiveChildGluingMap P cut horientation validP
            (rightDegenerateSelectedCellHomeomorph
              P cut horientation hleft hr z)) =
        P.polygonalMk validP ⟨cut.face.face, z⟩
    rw [rightDegenerateRealizationInvMap_childGluing,
      rightDegenerateChildGluingInvMap_selectedCell]
  · rw [rightDegeneratePreMap_retained
        P cut horientation hleft hr validP hface,
      retainedFaceMap,
      rightDegenerateRealizationInvMap_polygonalMk,
      rightDegenerateInvPreMap_retained_apply]
theorem rightDegenerateRealization_right_inverse_mk
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid)
    (y : (split P cut).PolygonalPreRealization) :
    rightDegenerateRealizationMap
        P cut horientation hleft hr validP
        (rightDegenerateInvPreMap
          P cut horientation hleft hr validP y) =
      (split P cut).polygonalMk
        (split_isSurfaceValid P cut validP) y := by
  rcases y with ⟨q, z⟩
  rcases face_cases P cut q with ⟨f, rfl⟩ | rfl
  · by_cases hface : f = cut.face.face
    · subst f
      rw [rightDegenerateInvPreMap_oldFace,
        rightDegenerateOldInvFaceMap_selected]
      change
        rightDegenerateRealizationMap
            P cut horientation hleft hr validP
            (rightDegenerateChildGluingInvMap
              P cut horientation hleft hr validP
              (positiveSelectedChildToGluing
                P cut horientation z)) =
          (split P cut).polygonalMk
            (split_isSurfaceValid P cut validP)
            ⟨oldFace P cut cut.face.face, z⟩
      rw [rightDegenerateRealizationMap_childGluingInv,
        positiveChildGluingMap_selectedChildToGluing]
    · rw [rightDegenerateInvPreMap_oldFace,
        rightDegenerateOldInvFaceMap_retained
          P cut horientation hleft hr validP hface]
      change
        rightDegenerateRealizationMap
            P cut horientation hleft hr validP
            (P.polygonalMk validP
              ⟨f, (retainedCellHomeomorph
                P cut hface).symm z⟩) =
          (split P cut).polygonalMk
            (split_isSurfaceValid P cut validP)
            ⟨oldFace P cut f, z⟩
      rw [rightDegenerateRealizationMap_polygonalMk,
        rightDegeneratePreMap_retained
          P cut horientation hleft hr validP hface,
        retainedFaceMap]
      simp
  · rw [rightDegenerateInvPreMap_rightFace]
    change
      rightDegenerateRealizationMap
          P cut horientation hleft hr validP
          (rightDegenerateChildGluingInvMap
            P cut horientation hleft hr validP
            (positiveRightChildToGluing
              P cut horientation z)) =
        (split P cut).polygonalMk
          (split_isSurfaceValid P cut validP)
          ⟨rightFace P cut, z⟩
    rw [rightDegenerateRealizationMap_childGluingInv,
      positiveChildGluingMap_rightChildToGluing]
noncomputable def rightDegenerateRealizationEquivData
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) :
    RealizationEquivData P (split P cut) validP
      (split_isSurfaceValid P cut validP) where
  toPre :=
    rightDegeneratePreMap
      P cut horientation hleft hr validP
  invPre :=
    rightDegenerateInvPreMap
      P cut horientation hleft hr validP
  continuous_toPre :=
    continuous_rightDegeneratePreMap
      P cut horientation hleft hr validP
  continuous_invPre :=
    continuous_rightDegenerateInvPreMap
      P cut horientation hleft hr validP
  to_respects := fun _ _ hxy =>
    rightDegeneratePreMap_respects
      P cut horientation hleft hr validP hxy
  inv_respects := fun _ _ hxy =>
    rightDegenerateInvPreMap_respects
      P cut horientation hleft hr validP hxy
  left_inverse_mk :=
    rightDegenerateRealization_left_inverse_mk
      P cut horientation hleft hr validP
  right_inverse_mk :=
    rightDegenerateRealization_right_inverse_mk
      P cut horientation hleft hr validP
theorem rightDegeneratePolygonallyEquivalent
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hleft : cut.left = []) (hr : 0 < cut.right.length)
    (validP : P.IsSurfaceValid) :
    P.PolygonallyEquivalent (split P cut) validP
      (split_isSurfaceValid P cut validP) :=
  (rightDegenerateRealizationEquivData
    P cut horientation hleft hr validP).polygonallyEquivalent
theorem leftDegeneratePolygonallyEquivalent
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (hl : 0 < cut.left.length) (hright : cut.right = [])
    (validP : P.IsSurfaceValid) :
    P.PolygonallyEquivalent (split P cut) validP
      (split_isSurfaceValid P cut validP) := by
  have hswapOrientation :
      cut.swap.face.orientation = false := by
    simpa [P2Cut.swap] using horientation
  have hswapLeft : cut.swap.left = [] := by
    simpa [P2Cut.swap] using hright
  have hswapRight : 0 < cut.swap.right.length := by
    simpa [P2Cut.swap] using hl
  let validSwap :=
    split_isSurfaceValid P cut.swap validP
  exact
    (rightDegeneratePolygonallyEquivalent
      P cut.swap hswapOrientation hswapLeft hswapRight validP).trans
      ((swapSignedPresentationIso P cut).polygonallyEquivalent
        validSwap (split_isSurfaceValid P cut validP))
theorem positiveOneSidedPolygonallyEquivalent
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = false)
    (honeSided :
      (cut.left = [] ∧ 0 < cut.right.length) ∨
        (0 < cut.left.length ∧ cut.right = []))
    (validP : P.IsSurfaceValid) :
    P.PolygonallyEquivalent (split P cut) validP
      (split_isSurfaceValid P cut validP) := by
  rcases honeSided with ⟨hleft, hr⟩ | ⟨hl, hright⟩
  · exact rightDegeneratePolygonallyEquivalent
      P cut horientation hleft hr validP
  · exact leftDegeneratePolygonallyEquivalent
      P cut horientation hl hright validP
theorem negativeOneSidedPolygonallyEquivalent
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (horientation : cut.face.orientation = true)
    (honeSided :
      (cut.left = [] ∧ 0 < cut.right.length) ∨
        (0 < cut.left.length ∧ cut.right = []))
    (validP : P.IsSurfaceValid) :
    P.PolygonallyEquivalent (split P cut) validP
      (split_isSurfaceValid P cut validP) := by
  have hflipOrientation :
      cut.flip.face.orientation = false := by
    simp [P2Cut.flip, OrientedFace.flip, horientation]
  have hflipOneSided :
      (cut.flip.left = [] ∧ 0 < cut.flip.right.length) ∨
        (0 < cut.flip.left.length ∧ cut.flip.right = []) := by
    rcases honeSided with ⟨hleft, hr⟩ | ⟨hl, hright⟩
    · right
      constructor
      · simpa [P2Cut.flip, inverseWord] using hr
      · simp [P2Cut.flip, inverseWord, hleft]
    · left
      constructor
      · simp [P2Cut.flip, inverseWord, hright]
      · simpa [P2Cut.flip, inverseWord] using hl
  let validFlip :=
    split_isSurfaceValid P cut.flip validP
  exact
    (positiveOneSidedPolygonallyEquivalent
      P cut.flip hflipOrientation hflipOneSided validP).trans
      ((flipSignedPresentationIso P cut).polygonallyEquivalent
        validFlip (split_isSurfaceValid P cut validP))
theorem oneSidedPolygonallyEquivalent
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (honeSided :
      (cut.left = [] ∧ 0 < cut.right.length) ∨
        (0 < cut.left.length ∧ cut.right = []))
    (validP : P.IsSurfaceValid) :
    P.PolygonallyEquivalent (split P cut) validP
      (split_isSurfaceValid P cut validP) := by
  cases horientation : cut.face.orientation
  · exact positiveOneSidedPolygonallyEquivalent
      P cut horientation honeSided validP
  · exact negativeOneSidedPolygonallyEquivalent
      P cut horientation honeSided validP
end P2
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
def retain {n : ℕ} (v : List (L n)) : List (L (n+1)) := v.map (fun u => (u.1.castSucc,u.2))
def cutFamily (X : Family) (i : Fin X.2.length) (rev : Bool) (A B : List (L X.1)) : Family :=
  let left := orient rev (retain A ++ [(Fin.last X.1,false)])
  let right := orient rev ((Fin.last X.1,true)::retain B)
  ⟨X.1+1, List.ofFn (Fin.lastCases right (fun j => if j=i then left else retain (X.2.get j)))⟩

private theorem ofFn_replace {α β : Type*} (w : List α) (i : Fin w.length) (f : α → β) (a : β) :
    List.ofFn (fun j : Fin w.length => if j=i then a else f (w.get j)) = (w.map f).set i.val a := by
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp [List.getElem_set,Fin.ext_iff,List.get_eq_getElem,eq_comm]

private theorem ofFn_split {α β : Type*} (w : List α) (i : Fin w.length) (f : α → β) (a b : β) :
    List.ofFn (Fin.lastCases b (fun j : Fin w.length => if j=i then a else f (w.get j))) =
      ((w.map f).set i.val a) ++ [b] := by
  rw [List.ofFn_succ']
  simp only [Fin.lastCases_castSucc,Fin.lastCases_last,ofFn_replace,List.concat_eq_append]

theorem code_cast {n : ℕ} (d : SignedDart (Fin n)) :
  code (P1.castSuccDart d) = ((code d).1.castSucc,(code d).2) := by cases d <;> rfl

theorem retain_code {n : ℕ} (w : List (SignedDart (Fin n))) :
  (P2.retainWord w).map code = retain (w.map code) := by
  simp [retain,P2.retainWord,List.map_map,Function.comp_def,code_cast]

theorem stored_code {n : ℕ} (r : Bool) (w : List (SignedDart (Fin n))) :
  (P2.storedWord r w).map code = orient r (w.map code) := by rw [orient_code]; rfl

theorem raw_cut (P : FiniteCyclicPresentation) (c : P2Cut P) :
  raw (P2.split P c) = cutFamily (raw P) (fi P c.face.face) c.face.orientation (c.left.map code) (c.right.map code) := by
  change (⟨P.edgeCount+1,(List.ofFn (P2.faceWord P c)).map (List.map code)⟩ : Family) =
    ⟨_,List.ofFn (Fin.lastCases _ (fun j => if j=fi P c.face.face then _ else retain ((words P).get j)))⟩
  congr 1
  change (List.ofFn (Fin.lastCases (P2.rightBoundary P c) (fun j : P.Face => if j=c.face.face then P2.selectedBoundary P c else P2.retainWord (P.faces.get j)))).map _ = _
  rw [ofFn_split,ofFn_split,List.map_append,List.map_set]
  simp only [P2.selectedBoundary,P2.rightBoundary,P2.selectedOrientedBoundary,P2.rightOrientedBoundary,stored_code,
    List.map_append,List.map_cons,List.map_nil,retain_code,List.map_map,Function.comp_def,words]
  rfl

def RCut (cond : ∀ {n : ℕ}, List (L n) → List (L n) → Prop) (X Y : Family) :=
  ∃ (i : Fin X.2.length) (rev : Bool) (A B : List (L X.1)),
    (orient rev (X.2.get i)).IsRotated (A++B) ∧ cond A B ∧ Y=cutFamily X i rev A B

theorem cut_from (P : FiniteCyclicPresentation) (i : Fin (words P).length) (r : Bool)
    (A B : List (L P.edgeCount)) (h : (orient r ((words P).get i)).IsRotated (A++B)) :
    ∃ c : P2Cut P, c.left=A.map SurfaceWordAlphabet.asDart ∧ c.right=B.map SurfaceWordAlphabet.asDart ∧
      raw (P2.split P c) = cutFamily (raw P) i r A B := by
  obtain ⟨f,rfl⟩ := (fi P).surjective i
  rw [word_eq,orient_code] at h
  let c : P2Cut P := ⟨⟨f,r⟩,A.map SurfaceWordAlphabet.asDart,B.map SurfaceWordAlphabet.asDart,by
    simpa [orientedBoundary,List.map_append,List.map_map,Function.comp_def,read_code] using h.map SurfaceWordAlphabet.asDart⟩
  refine ⟨c,rfl,rfl,?_⟩
  simpa [c,List.map_map,Function.comp_def,code_read] using raw_cut P c

theorem monogon_home (X Y : Family) (vx : good X) (_ : good Y)
    (h : RCut (fun A B => (A=[] ∧ B≠[]) ∨ (A≠[] ∧ B=[])) X Y) : Nonempty (space X ≃ₜ space Y) := by
  obtain ⟨P,rfl⟩ := raw_surjective X
  obtain ⟨i,r,A,B,rot,cond,rfl⟩ := h
  obtain ⟨c,hA,hB,hh⟩ := cut_from P i r A B rot
  rw [←hh]
  have hd : (c.left=[] ∧ 0<c.right.length) ∨ (0<c.left.length ∧ c.right=[]) := by
    simpa [hA,hB,List.length_pos_iff,List.map_eq_nil_iff] using cond
  let vp := valid_of_good P vx
  obtain ⟨g⟩ := P2.oneSidedPolygonallyEquivalent P c hd vp
  exact ⟨((home P vp).symm.trans g).trans (home _ _)⟩
end
end PoincareRawPolygon
end
theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R2_H2_R1.H4 :=
  PoincareRawPolygon.monogon_home
