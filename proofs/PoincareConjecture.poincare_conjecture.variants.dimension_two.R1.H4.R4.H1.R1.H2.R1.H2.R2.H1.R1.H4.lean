import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
# Ordering completed blocks of a signed polygon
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

/- ClassificationOfSurfaces.CellComplexQuotient -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace SurfaceCellComplex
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
end BoundaryPairing
end SurfaceCellComplex
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Representatives -/
section
open scoped Manifold
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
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
@[simp]
theorem edgeOfDart_flip {α : Type*} (d : SignedDart α) :
    edgeOfDart d.flip = edgeOfDart d := by
  cases d <;> rfl
def inverseWord {α : Type*} (word : List (SignedDart α)) :
    List (SignedDart α) :=
  word.reverse.map SignedDart.flip
@[simp]
theorem inverseWord_inverseWord {α : Type*} (word : List (SignedDart α)) :
    inverseWord (inverseWord word) = word := by
  simp [inverseWord, List.map_map, Function.comp_def]
@[simp]
theorem inverseWord_append {α : Type*}
    (left right : List (SignedDart α)) :
    inverseWord (left ++ right) = inverseWord right ++ inverseWord left := by
  simp [inverseWord]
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
def trans {α β γ : Type*}
    (e : EdgeRelabeling α β) (f : EdgeRelabeling β γ) : EdgeRelabeling α γ where
  edgeEquiv := e.edgeEquiv.trans f.edgeEquiv
  reverse := fun a ↦ Bool.xor (e.reverse a) (f.reverse (e.edgeEquiv a))
def ofEquiv {α β : Type*} (e : α ≃ β) : EdgeRelabeling α β where
  edgeEquiv := e
  reverse := fun _ ↦ false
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
theorem mapDart_trans {α β γ : Type*}
    (e : EdgeRelabeling α β) (f : EdgeRelabeling β γ) (d : SignedDart α) :
    (e.trans f).mapDart d = f.mapDart (e.mapDart d) := by
  cases d with
  | pos a =>
      cases h₁ : e.reverse a <;>
        cases h₂ : f.reverse (e.edgeEquiv a) <;>
          simp [mapDart, trans, h₁, h₂]
  | neg a =>
      cases h₁ : e.reverse a <;>
        cases h₂ : f.reverse (e.edgeEquiv a) <;>
          simp [mapDart, trans, h₁, h₂]
@[simp]
theorem mapDart_ofEquiv {α β : Type*} (e : α ≃ β) (d : SignedDart α) :
    (ofEquiv e).mapDart d = SignedDart.mapEquiv e d := by
  cases d <;> rfl
@[simp]
theorem map_mapDart_ofEquiv {α β : Type*} (e : α ≃ β) (l : List (SignedDart α)) :
    l.map (ofEquiv e).mapDart = l.map (SignedDart.mapEquiv e) := by
  induction l with
  | nil => rfl
  | cons d l ih =>
      simp only [List.map_cons, mapDart_ofEquiv, ih]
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
theorem map_mapDart_trans {α β γ : Type*}
    (e : EdgeRelabeling α β) (f : EdgeRelabeling β γ) (l : List (SignedDart α)) :
    l.map (e.trans f).mapDart = (l.map e.mapDart).map f.mapDart := by
  induction l with
  | nil => rfl
  | cons d l ih =>
      simp only [List.map_cons, mapDart_trans, ih]
end EdgeRelabeling
@[simp]
theorem edgeOfDart_mapEquiv {α β : Type*} (e : α ≃ β) (d : SignedDart α) :
    edgeOfDart (SignedDart.mapEquiv e d) = e (edgeOfDart d) := by
  cases d <;> rfl
structure OrientedFace (P : FiniteCyclicPresentation) where
  face : P.Face
  orientation : Bool
deriving DecidableEq, Fintype
namespace OrientedFace
def pos {P : FiniteCyclicPresentation} (f : P.Face) : P.OrientedFace :=
  ⟨f, false⟩
def neg {P : FiniteCyclicPresentation} (f : P.Face) : P.OrientedFace :=
  ⟨f, true⟩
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
def IsSurfaceValid (P : FiniteCyclicPresentation) : Prop :=
  Nonempty P.Face ∧
    (∀ f, P.boundary f ≠ []) ∧
    (∀ f g, (P.boundary f).IsRotated (P.boundary g) → f = g) ∧
    ∀ e, P.edgeMultiplicity e = 1 ∨ P.edgeMultiplicity e = 2
abbrev emptyWordSphere : FiniteCyclicPresentation where
  edgeCount := 0
  faces := [[]]
abbrev twoMonogonSphere : FiniteCyclicPresentation where
  edgeCount := 1
  faces := [[.pos 0], [.neg 0]]
theorem emptyWordSphere_boundary (f : emptyWordSphere.Face) :
    emptyWordSphere.boundary f = [] := by
  simp [boundary, emptyWordSphere]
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
theorem IsEmptyWordSphere.boundary_eq_nil
    {P : FiniteCyclicPresentation} (h : P.IsEmptyWordSphere) (f : P.Face) :
    P.boundary f = [] := by
  rcases h with ⟨e⟩
  let p := e.faceEquiv.symm f
  have hlength := e.boundary_length_eq p
  rw [e.faceEquiv.apply_symm_apply] at hlength
  have hzero : (P.boundary f).length = 0 := by
    simpa only [emptyWordSphere_boundary, List.length_nil] using hlength.symm
  exact List.length_eq_zero_iff.mp hzero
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
theorem isSurfaceValid {P Q : FiniteCyclicPresentation}
    (hPQ : P1Subdivision P Q) (h : P.IsSurfaceValid) :
    Q.IsSurfaceValid := by
  rcases hPQ with ⟨a, ⟨e⟩⟩
  exact e.isSurfaceValid (P1.expand_isSurfaceValid P a h)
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
def IsNondegenerate {P : FiniteCyclicPresentation} (cut : P2Cut P) : Prop :=
  cut.left ≠ [] ∧ cut.right ≠ []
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
theorem retainWord_append {n : ℕ}
    (left right : List (SignedDart (Fin n))) :
    retainWord (left ++ right) = retainWord left ++ retainWord right := by
  simp [retainWord]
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
def P2Subdivision (P Q : FiniteCyclicPresentation) : Prop :=
  ∃ cut : P2Cut P,
    (cut.IsNondegenerate ∨ P.IsEmptyWordSphere) ∧
      Nonempty (SignedPresentationIso (P2.split P cut) Q)
namespace P2Subdivision
theorem canonical (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (hcut : cut.IsNondegenerate) :
    P2Subdivision P (P2.split P cut) :=
  ⟨cut, Or.inl hcut, ⟨SignedPresentationIso.refl _⟩⟩
theorem isSurfaceValid {P Q : FiniteCyclicPresentation}
    (hPQ : P2Subdivision P Q) (h : P.IsSurfaceValid) :
    Q.IsSurfaceValid := by
  rcases hPQ with ⟨cut, _hcut, ⟨e⟩⟩
  exact e.isSurfaceValid (P2.split_isSurfaceValid P cut h)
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
def SubdivisionStep (P Q : FiniteCyclicPresentation) : Prop :=
  Nonempty (SignedPresentationIso P Q) ∨
    P1Subdivision P Q ∨ P2Subdivision P Q
namespace SubdivisionStep
theorem signedIso {P Q : FiniteCyclicPresentation}
    (e : SignedPresentationIso P Q) :
    SubdivisionStep P Q :=
  Or.inl ⟨e⟩
theorem p2 {P Q : FiniteCyclicPresentation}
    (h : P2Subdivision P Q) :
    SubdivisionStep P Q :=
  Or.inr (Or.inr h)
theorem isSurfaceValid {P Q : FiniteCyclicPresentation}
    (hPQ : SubdivisionStep P Q) (validP : P.IsSurfaceValid) :
    Q.IsSurfaceValid := by
  rcases hPQ with hIso | hrest
  · rcases hIso with ⟨e⟩
    exact e.isSurfaceValid validP
  · rcases hrest with hP1 | hP2
    · exact hP1.isSurfaceValid validP
    · exact hP2.isSurfaceValid validP
end SubdivisionStep
def Subdivides (P Q : FiniteCyclicPresentation) : Prop :=
  Relation.ReflTransGen SubdivisionStep P Q
namespace Subdivides
theorem refl (P : FiniteCyclicPresentation) : Subdivides P P :=
  Relation.ReflTransGen.refl
theorem single {P Q : FiniteCyclicPresentation}
    (h : SubdivisionStep P Q) : Subdivides P Q :=
  Relation.ReflTransGen.single h
theorem signedIso {P Q : FiniteCyclicPresentation}
    (e : SignedPresentationIso P Q) : Subdivides P Q :=
  single (SubdivisionStep.signedIso e)
theorem p2 {P Q : FiniteCyclicPresentation}
    (h : P2Subdivision P Q) : Subdivides P Q :=
  single (SubdivisionStep.p2 h)
theorem isSurfaceValid {P Q : FiniteCyclicPresentation}
    (hPQ : Subdivides P Q) (validP : P.IsSurfaceValid) :
    Q.IsSurfaceValid := by
  induction hPQ with
  | refl =>
      exact validP
  | tail _ hstep ih =>
      exact hstep.isSurfaceValid ih
end Subdivides
def HasCommonSubdivision (P Q : FiniteCyclicPresentation) : Prop :=
  ∃ R : FiniteCyclicPresentation, Subdivides P R ∧ Subdivides Q R
namespace HasCommonSubdivision
end HasCommonSubdivision
namespace MoveEquivalent
end MoveEquivalent
namespace PolygonallyEquivalent
end PolygonallyEquivalent
end FiniteCyclicPresentation
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ClassificationOfSurfaces.FiniteCyclicDyck -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
namespace FiniteCyclicPresentation
open SurfaceCellComplex
namespace Dyck
abbrev oneFace {n : ℕ} (word : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation where
  edgeCount := n
  faces := [word]
theorem oneFace_boundary_zero {n : ℕ} (word : List (SignedDart (Fin n))) :
    (oneFace word).boundary 0 = word :=
  rfl
abbrev source {n : ℕ} (a : Fin n)
    (U V X : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation :=
  oneFace (([.pos a] ++ U) ++ (V ++ [.neg a] ++ X))
abbrev target {n : ℕ} (a : Fin n)
    (U V X : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation :=
  oneFace ((U ++ [.neg a]) ++ (X ++ [.pos a] ++ V))
def sourceCut {n : ℕ} (a : Fin n)
    (U V X : List (SignedDart (Fin n))) :
    P2Cut (source a U V X) where
  face := .pos 0
  left := [.pos a] ++ U
  right := V ++ [.neg a] ++ X
  boundary_rotated := by
    change
      (([SignedDart.pos a] ++ U) ++
          (V ++ [SignedDart.neg a] ++ X)).IsRotated
        (([SignedDart.pos a] ++ U) ++
          (V ++ [SignedDart.neg a] ++ X))
    exact List.IsRotated.refl _
def targetCut {n : ℕ} (a : Fin n)
    (U V X : List (SignedDart (Fin n))) :
    P2Cut (target a U V X) where
  face := .pos 0
  left := U ++ [.neg a]
  right := X ++ [.pos a] ++ V
  boundary_rotated := by
    change
      ((U ++ [SignedDart.neg a]) ++
          (X ++ [SignedDart.pos a] ++ V)).IsRotated
        ((U ++ [SignedDart.neg a]) ++
          (X ++ [SignedDart.pos a] ++ V))
    exact List.IsRotated.refl _
theorem sourceCut_isNondegenerate {n : ℕ} (a : Fin n)
    (U V X : List (SignedDart (Fin n))) :
    (sourceCut a U V X).IsNondegenerate := by
  constructor <;> simp [sourceCut]
theorem targetCut_isNondegenerate {n : ℕ} (a : Fin n)
    (U V X : List (SignedDart (Fin n))) :
    (targetCut a U V X).IsNondegenerate := by
  constructor <;> simp [targetCut]
def commonEdgeRelabeling {n : ℕ} (a : Fin n) :
    EdgeRelabeling (Fin (n + 1)) (Fin (n + 1)) where
  edgeEquiv := Equiv.swap a.castSucc (Fin.last n)
  reverse := fun e ↦ e = a.castSucc
@[simp]
theorem commonEdgeRelabeling_pos_old {n : ℕ} (a : Fin n) :
    (commonEdgeRelabeling a).mapDart (.pos a.castSucc) =
      .neg (Fin.last n) := by
  simp [commonEdgeRelabeling, EdgeRelabeling.mapDart]
@[simp]
theorem commonEdgeRelabeling_neg_old {n : ℕ} (a : Fin n) :
    (commonEdgeRelabeling a).mapDart (.neg a.castSucc) =
      .pos (Fin.last n) := by
  simp [commonEdgeRelabeling, EdgeRelabeling.mapDart]
@[simp]
theorem commonEdgeRelabeling_pos_fresh {n : ℕ} (a : Fin n) :
    (commonEdgeRelabeling a).mapDart (.pos (Fin.last n)) =
      .pos a.castSucc := by
  simp [commonEdgeRelabeling, EdgeRelabeling.mapDart,
    (Fin.castSucc_ne_last a).symm]
@[simp]
theorem commonEdgeRelabeling_neg_fresh {n : ℕ} (a : Fin n) :
    (commonEdgeRelabeling a).mapDart (.neg (Fin.last n)) =
      .neg a.castSucc := by
  simp [commonEdgeRelabeling, EdgeRelabeling.mapDart,
    (Fin.castSucc_ne_last a).symm]
theorem commonEdgeRelabeling_castSucc_of_ne {n : ℕ} (a e : Fin n)
    (h : e ≠ a) (orientation : Bool) :
    (commonEdgeRelabeling a).mapDart
        (if orientation then .neg e.castSucc else .pos e.castSucc) =
      if orientation then .neg e.castSucc else .pos e.castSucc := by
  have hcast : e.castSucc ≠ a.castSucc :=
    fun heq ↦ h (Fin.castSucc_injective _ heq)
  have hfresh : e.castSucc ≠ Fin.last n :=
    Fin.castSucc_ne_last e
  cases orientation <;>
    simp [commonEdgeRelabeling, EdgeRelabeling.mapDart, hcast,
      Equiv.swap_apply_of_ne_of_ne hcast hfresh]
theorem commonEdgeRelabeling_retainWord {n : ℕ} (a : Fin n)
    (word : List (SignedDart (Fin n)))
    (ha : a ∉ word.map edgeOfDart) :
    (P2.retainWord word).map (commonEdgeRelabeling a).mapDart =
      P2.retainWord word := by
  induction word with
  | nil =>
      rfl
  | cons d word ih =>
      have hda : edgeOfDart d ≠ a := by
        intro h
        apply ha
        simp [h]
      have htail : a ∉ word.map edgeOfDart := by
        intro h
        exact ha (by simp [h])
      change
        (commonEdgeRelabeling a).mapDart (P1.castSuccDart d) ::
            (P2.retainWord word).map (commonEdgeRelabeling a).mapDart =
          P1.castSuccDart d :: P2.retainWord word
      rw [ih htail]
      congr 1
      cases d with
      | pos e =>
          exact commonEdgeRelabeling_castSucc_of_ne a e hda false
      | neg e =>
          exact commonEdgeRelabeling_castSucc_of_ne a e hda true
def commonFaceEquiv {n : ℕ} (a : Fin n)
    (U V X : List (SignedDart (Fin n))) :
    (P2.split (target a U V X) (targetCut a U V X)).Face ≃
      (P2.split (source a U V X) (sourceCut a U V X)).Face :=
  (P2.faceEquiv (target a U V X) (targetCut a U V X)).symm.trans
    (P2.faceEquiv (source a U V X) (sourceCut a U V X))
@[simp]
theorem commonFaceEquiv_selected {n : ℕ} (a : Fin n)
    (U V X : List (SignedDart (Fin n))) :
    commonFaceEquiv a U V X
        (P2.oldFace (target a U V X) (targetCut a U V X) 0) =
      P2.oldFace (source a U V X) (sourceCut a U V X) 0 :=
  rfl
theorem commonFaceEquiv_right {n : ℕ} (a : Fin n)
    (U V X : List (SignedDart (Fin n))) :
    commonFaceEquiv a U V X
        (P2.rightFace (target a U V X) (targetCut a U V X)) =
      P2.rightFace (source a U V X) (sourceCut a U V X) :=
  rfl
theorem split_target_boundary_selected {n : ℕ} (a : Fin n)
    (U V X : List (SignedDart (Fin n))) :
    (P2.split (target a U V X) (targetCut a U V X)).boundary
        (P2.oldFace (target a U V X) (targetCut a U V X) 0) =
      P2.selectedBoundary (target a U V X) (targetCut a U V X) := by
  change
    (P2.split (target a U V X) (targetCut a U V X)).boundary
        (P2.oldFace (target a U V X) (targetCut a U V X)
          (targetCut a U V X).face.face) =
      P2.selectedBoundary (target a U V X) (targetCut a U V X)
  exact P2.split_boundary_selected (target a U V X) (targetCut a U V X)
theorem split_source_boundary_selected {n : ℕ} (a : Fin n)
    (U V X : List (SignedDart (Fin n))) :
    (P2.split (source a U V X) (sourceCut a U V X)).boundary
        (P2.oldFace (source a U V X) (sourceCut a U V X) 0) =
      P2.selectedBoundary (source a U V X) (sourceCut a U V X) := by
  change
    (P2.split (source a U V X) (sourceCut a U V X)).boundary
        (P2.oldFace (source a U V X) (sourceCut a U V X)
          (sourceCut a U V X).face.face) =
      P2.selectedBoundary (source a U V X) (sourceCut a U V X)
  exact P2.split_boundary_selected (source a U V X) (sourceCut a U V X)
theorem split_target_boundary_right {n : ℕ} (a : Fin n)
    (U V X : List (SignedDart (Fin n))) :
    (P2.split (target a U V X) (targetCut a U V X)).boundary
        (P2.rightFace (target a U V X) (targetCut a U V X)) =
      P2.rightBoundary (target a U V X) (targetCut a U V X) :=
  P2.split_boundary_right (target a U V X) (targetCut a U V X)
theorem split_source_boundary_right {n : ℕ} (a : Fin n)
    (U V X : List (SignedDart (Fin n))) :
    (P2.split (source a U V X) (sourceCut a U V X)).boundary
        (P2.rightFace (source a U V X) (sourceCut a U V X)) =
      P2.rightBoundary (source a U V X) (sourceCut a U V X) :=
  P2.split_boundary_right (source a U V X) (sourceCut a U V X)
theorem map_selectedBoundary_isRotated {n : ℕ} (a : Fin n)
    (U V X : List (SignedDart (Fin n)))
    (haU : a ∉ U.map edgeOfDart) :
    ((P2.selectedBoundary (target a U V X) (targetCut a U V X)).map
      (commonEdgeRelabeling a).mapDart).IsRotated
        (P2.selectedBoundary (source a U V X) (sourceCut a U V X)) := by
  simp only [targetCut, sourceCut,
    OrientedFace.pos, P2.selectedBoundary, P2.storedWord_false,
    P2.selectedOrientedBoundary, P2.retainWord_append,
    P2.freshEdge, P1.freshEdge, List.map_append, List.map_singleton]
  rw [show P2.retainWord [SignedDart.neg a] =
      [SignedDart.neg a.castSucc] from rfl,
    show P2.retainWord [SignedDart.pos a] =
      [SignedDart.pos a.castSucc] from rfl,
    List.map_singleton,
    commonEdgeRelabeling_retainWord a U haU,
    commonEdgeRelabeling_neg_old,
    commonEdgeRelabeling_pos_fresh]
  exact List.isRotated_append
theorem map_rightBoundary_isRotated {n : ℕ} (a : Fin n)
    (U V X : List (SignedDart (Fin n)))
    (haV : a ∉ V.map edgeOfDart)
    (haX : a ∉ X.map edgeOfDart) :
    ((P2.rightBoundary (target a U V X) (targetCut a U V X)).map
      (commonEdgeRelabeling a).mapDart).IsRotated
        (P2.rightBoundary (source a U V X) (sourceCut a U V X)) := by
  simp only [targetCut, sourceCut,
    OrientedFace.pos, P2.rightBoundary, P2.storedWord_false,
    P2.rightOrientedBoundary, P2.retainWord_append,
    P2.freshEdge, P1.freshEdge, List.map_cons, List.map_append]
  rw [show P2.retainWord [SignedDart.pos a] =
      [SignedDart.pos a.castSucc] from rfl,
    show P2.retainWord [SignedDart.neg a] =
      [SignedDart.neg a.castSucc] from rfl,
    List.map_singleton,
    commonEdgeRelabeling_neg_fresh,
    commonEdgeRelabeling_retainWord a X haX,
    commonEdgeRelabeling_pos_old,
    commonEdgeRelabeling_retainWord a V haV]
  simpa only [List.cons_append, List.singleton_append, List.nil_append,
    List.append_assoc] using
    (List.isRotated_append
      (l := SignedDart.neg a.castSucc :: P2.retainWord X)
      (l' := SignedDart.neg (Fin.last n) :: P2.retainWord V))
def splitSignedPresentationIso {n : ℕ} (a : Fin n)
    (U V X : List (SignedDart (Fin n)))
    (haU : a ∉ U.map edgeOfDart)
    (haV : a ∉ V.map edgeOfDart)
    (haX : a ∉ X.map edgeOfDart) :
    SignedPresentationIso
      (P2.split (target a U V X) (targetCut a U V X))
      (P2.split (source a U V X) (sourceCut a U V X)) where
  edgeRelabeling := commonEdgeRelabeling a
  faceEquiv := commonFaceEquiv a U V X
  boundary_rotated := by
    intro q
    rcases P2.face_cases (target a U V X) (targetCut a U V X) q with
      ⟨f, rfl⟩ | rfl
    · have hf : f = 0 := by
        apply Fin.ext
        have hf' := f.isLt
        change f.val < 1 at hf'
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hf')
      subst f
      rw [commonFaceEquiv_selected,
        split_target_boundary_selected,
        split_source_boundary_selected]
      exact map_selectedBoundary_isRotated a U V X haU
    · rw [commonFaceEquiv_right,
        split_target_boundary_right,
        split_source_boundary_right]
      exact map_rightBoundary_isRotated a U V X haV haX
theorem hasCommonSubdivision {n : ℕ} (a : Fin n)
    (U V X : List (SignedDart (Fin n)))
    (haU : a ∉ U.map edgeOfDart)
    (haV : a ∉ V.map edgeOfDart)
    (haX : a ∉ X.map edgeOfDart) :
    HasCommonSubdivision (source a U V X) (target a U V X) := by
  let R := P2.split (source a U V X) (sourceCut a U V X)
  refine ⟨R, ?_, ?_⟩
  · exact Subdivides.p2
      (P2Subdivision.canonical _ _
        (sourceCut_isNondegenerate a U V X))
  · exact Subdivides.p2
      ⟨targetCut a U V X,
        Or.inl (targetCut_isNondegenerate a U V X),
        ⟨splitSignedPresentationIso a U V X haU haV haX⟩⟩
end Dyck
end FiniteCyclicPresentation
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ClassificationOfSurfaces.FiniteCyclicUnorientedRealization -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
open Complex
open scoped ComplexConjugate
namespace PolygonCell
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
def ofSignedPresentationIso (e : SignedPresentationIso P Q) :
    UnorientedPresentationIso P Q where
  edgeRelabeling := e.edgeRelabeling
  faceEquiv := e.faceEquiv
  reverseFace := fun _ ↦ false
  boundary_rotated := by
    intro f
    exact e.boundary_rotated f
end UnorientedPresentationIso
end FiniteCyclicPresentation
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ClassificationOfSurfaces.FiniteCyclicCrosscap -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
namespace FiniteCyclicPresentation
open SurfaceCellComplex
namespace Crosscap
abbrev source {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation :=
  Dyck.oneFace (([.pos a] ++ X) ++ ([.pos a] ++ Y))
abbrev target {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation :=
  Dyck.oneFace ((X ++ [.pos a]) ++ ([.pos a] ++ inverseWord Y))
def sourceCut {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    P2Cut (source a X Y) where
  face := .pos 0
  left := [.pos a] ++ X
  right := [.pos a] ++ Y
  boundary_rotated := by
    change
      (([SignedDart.pos a] ++ X) ++
          ([SignedDart.pos a] ++ Y)).IsRotated
        (([SignedDart.pos a] ++ X) ++
          ([SignedDart.pos a] ++ Y))
    exact List.IsRotated.refl _
def targetCut {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    P2Cut (target a X Y) where
  face := .pos 0
  left := X ++ [.pos a]
  right := [.pos a] ++ inverseWord Y
  boundary_rotated := by
    change
      ((X ++ [SignedDart.pos a]) ++
          ([SignedDart.pos a] ++ inverseWord Y)).IsRotated
        ((X ++ [SignedDart.pos a]) ++
          ([SignedDart.pos a] ++ inverseWord Y))
    exact List.IsRotated.refl _
theorem sourceCut_isNondegenerate {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    (sourceCut a X Y).IsNondegenerate := by
  constructor <;> simp [sourceCut]
theorem targetCut_isNondegenerate {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    (targetCut a X Y).IsNondegenerate := by
  constructor <;> simp [targetCut]
def commonEdgeRelabeling {n : ℕ} (a : Fin n) :
    EdgeRelabeling (Fin (n + 1)) (Fin (n + 1)) where
  edgeEquiv := Equiv.swap a.castSucc (Fin.last n)
  reverse := fun _ ↦ false
theorem commonEdgeRelabeling_pos_old {n : ℕ} (a : Fin n) :
    (commonEdgeRelabeling a).mapDart (.pos a.castSucc) =
      .pos (Fin.last n) := by
  simp [commonEdgeRelabeling, EdgeRelabeling.mapDart]
@[simp]
theorem commonEdgeRelabeling_pos_fresh {n : ℕ} (a : Fin n) :
    (commonEdgeRelabeling a).mapDart (.pos (Fin.last n)) =
      .pos a.castSucc := by
  simp [commonEdgeRelabeling, EdgeRelabeling.mapDart]
@[simp]
theorem commonEdgeRelabeling_neg_fresh {n : ℕ} (a : Fin n) :
    (commonEdgeRelabeling a).mapDart (.neg (Fin.last n)) =
      .neg a.castSucc := by
  simp [commonEdgeRelabeling, EdgeRelabeling.mapDart]
theorem commonEdgeRelabeling_retainWord {n : ℕ} (a : Fin n)
    (word : List (SignedDart (Fin n)))
    (ha : a ∉ word.map edgeOfDart) :
    (P2.retainWord word).map (commonEdgeRelabeling a).mapDart =
      P2.retainWord word := by
  induction word with
  | nil =>
      rfl
  | cons d word ih =>
      have hda : edgeOfDart d ≠ a := by
        intro h
        apply ha
        simp [h]
      have htail : a ∉ word.map edgeOfDart := by
        intro h
        exact ha (by simp [h])
      change
        (commonEdgeRelabeling a).mapDart (P1.castSuccDart d) ::
            (P2.retainWord word).map (commonEdgeRelabeling a).mapDart =
          P1.castSuccDart d :: P2.retainWord word
      rw [ih htail]
      congr 1
      cases d with
      | pos e =>
          have hcast : e.castSucc ≠ a.castSucc :=
            fun heq ↦ hda (Fin.castSucc_injective _ heq)
          simp [commonEdgeRelabeling, EdgeRelabeling.mapDart,
            Equiv.swap_apply_of_ne_of_ne hcast (Fin.castSucc_ne_last e)]
      | neg e =>
          have hcast : e.castSucc ≠ a.castSucc :=
            fun heq ↦ hda (Fin.castSucc_injective _ heq)
          simp [commonEdgeRelabeling, EdgeRelabeling.mapDart,
            Equiv.swap_apply_of_ne_of_ne hcast (Fin.castSucc_ne_last e)]
def commonFaceEquiv {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    (P2.split (target a X Y) (targetCut a X Y)).Face ≃
      (P2.split (source a X Y) (sourceCut a X Y)).Face :=
  (P2.faceEquiv (target a X Y) (targetCut a X Y)).symm.trans
    (P2.faceEquiv (source a X Y) (sourceCut a X Y))
@[simp]
theorem commonFaceEquiv_selected {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    commonFaceEquiv a X Y
        (P2.oldFace (target a X Y) (targetCut a X Y) 0) =
      P2.oldFace (source a X Y) (sourceCut a X Y) 0 :=
  rfl
@[simp]
theorem commonFaceEquiv_right {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    commonFaceEquiv a X Y
        (P2.rightFace (target a X Y) (targetCut a X Y)) =
      P2.rightFace (source a X Y) (sourceCut a X Y) :=
  rfl
def reverseCommonFace {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n)))
    (q : (P2.split (target a X Y) (targetCut a X Y)).Face) : Bool :=
  decide (q = P2.rightFace (target a X Y) (targetCut a X Y))
@[simp]
theorem reverseCommonFace_selected {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    reverseCommonFace a X Y
        (P2.oldFace (target a X Y) (targetCut a X Y) 0) = false := by
  simp [reverseCommonFace, P2.oldFace, P2.rightFace, P2.faceEquiv,
    target, Dyck.oneFace]
theorem reverseCommonFace_right {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    reverseCommonFace a X Y
        (P2.rightFace (target a X Y) (targetCut a X Y)) = true := by
  simp [reverseCommonFace]
theorem split_target_boundary_selected {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    (P2.split (target a X Y) (targetCut a X Y)).boundary
        (P2.oldFace (target a X Y) (targetCut a X Y) 0) =
      P2.selectedBoundary (target a X Y) (targetCut a X Y) := by
  change
    (P2.split (target a X Y) (targetCut a X Y)).boundary
        (P2.oldFace (target a X Y) (targetCut a X Y)
          (targetCut a X Y).face.face) =
      P2.selectedBoundary (target a X Y) (targetCut a X Y)
  exact P2.split_boundary_selected (target a X Y) (targetCut a X Y)
theorem split_source_boundary_selected {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    (P2.split (source a X Y) (sourceCut a X Y)).boundary
        (P2.oldFace (source a X Y) (sourceCut a X Y) 0) =
      P2.selectedBoundary (source a X Y) (sourceCut a X Y) := by
  change
    (P2.split (source a X Y) (sourceCut a X Y)).boundary
        (P2.oldFace (source a X Y) (sourceCut a X Y)
          (sourceCut a X Y).face.face) =
      P2.selectedBoundary (source a X Y) (sourceCut a X Y)
  exact P2.split_boundary_selected (source a X Y) (sourceCut a X Y)
theorem split_target_boundary_right {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    (P2.split (target a X Y) (targetCut a X Y)).boundary
        (P2.rightFace (target a X Y) (targetCut a X Y)) =
      P2.rightBoundary (target a X Y) (targetCut a X Y) :=
  P2.split_boundary_right (target a X Y) (targetCut a X Y)
theorem split_source_boundary_right {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    (P2.split (source a X Y) (sourceCut a X Y)).boundary
        (P2.rightFace (source a X Y) (sourceCut a X Y)) =
      P2.rightBoundary (source a X Y) (sourceCut a X Y) :=
  P2.split_boundary_right (source a X Y) (sourceCut a X Y)
theorem map_selectedBoundary_isRotated {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n)))
    (haX : a ∉ X.map edgeOfDart) :
    ((P2.selectedBoundary (target a X Y) (targetCut a X Y)).map
      (commonEdgeRelabeling a).mapDart).IsRotated
        (P2.selectedBoundary (source a X Y) (sourceCut a X Y)) := by
  simp only [targetCut, sourceCut, OrientedFace.pos,
    P2.selectedBoundary, P2.storedWord_false,
    P2.selectedOrientedBoundary, P2.retainWord_append,
    P2.freshEdge, P1.freshEdge, List.map_append, List.map_singleton]
  rw [show P2.retainWord [SignedDart.pos a] =
      [SignedDart.pos a.castSucc] from rfl,
    List.map_singleton,
    commonEdgeRelabeling_retainWord a X haX,
    commonEdgeRelabeling_pos_old,
    commonEdgeRelabeling_pos_fresh]
  exact List.isRotated_append
theorem map_rightBoundary_isRotated_inverse {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n)))
    (haY : a ∉ Y.map edgeOfDart) :
    ((P2.rightBoundary (target a X Y) (targetCut a X Y)).map
      (commonEdgeRelabeling a).mapDart).IsRotated
        (inverseWord
          (P2.rightBoundary (source a X Y) (sourceCut a X Y))) := by
  simp only [targetCut, sourceCut, OrientedFace.pos,
    P2.rightBoundary, P2.storedWord_false,
    P2.rightOrientedBoundary, P2.retainWord_append,
    P2.freshEdge, P1.freshEdge, List.map_cons, List.map_append]
  rw [show P2.retainWord [SignedDart.pos a] =
      [SignedDart.pos a.castSucc] from rfl,
    List.map_singleton,
    commonEdgeRelabeling_neg_fresh,
    commonEdgeRelabeling_pos_old,
    commonEdgeRelabeling_retainWord a (inverseWord Y) (by
      simpa [map_edgeOfDart_inverseWord] using haY)]
  rw [show
    inverseWord
        (SignedDart.neg (Fin.last n) ::
          ([SignedDart.pos a.castSucc] ++ P2.retainWord Y)) =
      inverseWord (P2.retainWord Y) ++
        [SignedDart.neg a.castSucc, SignedDart.pos (Fin.last n)] by
    simp [inverseWord, SignedDart.flip]]
  rw [P2.retainWord_inverseWord]
  simpa only [List.cons_append, List.singleton_append, List.nil_append,
    List.append_assoc] using
    (List.isRotated_append
      (l := [SignedDart.neg a.castSucc, SignedDart.pos (Fin.last n)])
      (l' := inverseWord (P2.retainWord Y)))
def splitUnorientedPresentationIso {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n)))
    (haX : a ∉ X.map edgeOfDart)
    (haY : a ∉ Y.map edgeOfDart) :
    UnorientedPresentationIso
      (P2.split (target a X Y) (targetCut a X Y))
      (P2.split (source a X Y) (sourceCut a X Y)) where
  edgeRelabeling := commonEdgeRelabeling a
  faceEquiv := commonFaceEquiv a X Y
  reverseFace := reverseCommonFace a X Y
  boundary_rotated := by
    intro q
    rcases P2.face_cases (target a X Y) (targetCut a X Y) q with
        ⟨f, rfl⟩ | rfl
    · have hf : f = 0 := by
        apply Fin.ext
        have hf' := f.isLt
        change f.val < 1 at hf'
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hf')
      subst f
      rw [commonFaceEquiv_selected, reverseCommonFace_selected,
        split_target_boundary_selected]
      change
        ((P2.selectedBoundary (target a X Y) (targetCut a X Y)).map
          (commonEdgeRelabeling a).mapDart).IsRotated
            ((P2.split (source a X Y) (sourceCut a X Y)).orientedBoundary
              (.pos (P2.oldFace (source a X Y) (sourceCut a X Y) 0)))
      rw [orientedBoundary_pos, split_source_boundary_selected]
      exact map_selectedBoundary_isRotated a X Y haX
    · rw [commonFaceEquiv_right, reverseCommonFace_right,
        split_target_boundary_right]
      change
        ((P2.rightBoundary (target a X Y) (targetCut a X Y)).map
          (commonEdgeRelabeling a).mapDart).IsRotated
            ((P2.split (source a X Y) (sourceCut a X Y)).orientedBoundary
              (.neg (P2.rightFace (source a X Y) (sourceCut a X Y))))
      rw [orientedBoundary_neg, split_source_boundary_right]
      exact map_rightBoundary_isRotated_inverse a X Y haY
end Crosscap
end FiniteCyclicPresentation
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ClassificationOfSurfaces.FiniteCyclicNormalization -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
namespace FiniteCyclicPresentation
structure ValidPresentation where
  presentation : FiniteCyclicPresentation
  valid : presentation.IsSurfaceValid
namespace ValidPresentation
theorem ext {P Q : ValidPresentation}
    (h : P.presentation = Q.presentation) :
    P = Q := by
  cases P with
  | mk presentation valid =>
      cases Q with
      | mk presentation' valid' =>
          dsimp at h
          subst presentation'
          rfl
end ValidPresentation
inductive NormalizationStep : ValidPresentation → ValidPresentation → Prop
  | commonSubdivision {P Q : ValidPresentation}
      (h : HasCommonSubdivision P.presentation Q.presentation) :
      NormalizationStep P Q
  | unoriented {P Q : ValidPresentation}
      (h : Nonempty (UnorientedPresentationIso P.presentation Q.presentation) ∨
        Nonempty (UnorientedPresentationIso Q.presentation P.presentation)) :
      NormalizationStep P Q
  | oneSidedP2 {P : ValidPresentation}
      (cut : P2Cut P.presentation)
      (honeSided :
        (cut.left = [] ∧ 0 < cut.right.length) ∨
          (0 < cut.left.length ∧ cut.right = [])) :
      NormalizationStep P
        ⟨P2.split P.presentation cut,
          P2.split_isSurfaceValid P.presentation cut P.valid⟩
namespace NormalizationStep
theorem ofUnorientedIsoSymm {P Q : ValidPresentation}
    (e : UnorientedPresentationIso Q.presentation P.presentation) :
    NormalizationStep P Q :=
  .unoriented (Or.inr ⟨e⟩)
end NormalizationStep
def NormalizationEquivalent (P Q : ValidPresentation) : Prop :=
  Relation.EqvGen NormalizationStep P Q
namespace NormalizationEquivalent
theorem refl (P : ValidPresentation) : NormalizationEquivalent P P :=
  Relation.EqvGen.refl P
theorem ofStep {P Q : ValidPresentation} (h : NormalizationStep P Q) :
    NormalizationEquivalent P Q :=
  Relation.EqvGen.rel P Q h
theorem ofCommonSubdivision {P Q : ValidPresentation}
    (h : HasCommonSubdivision P.presentation Q.presentation) :
    NormalizationEquivalent P Q :=
  ofStep (.commonSubdivision h)
theorem ofSubdivides {P Q : ValidPresentation}
    (h : Subdivides P.presentation Q.presentation) :
    NormalizationEquivalent P Q :=
  ofCommonSubdivision ⟨Q.presentation, h, Subdivides.refl Q.presentation⟩
theorem ofSignedIso {P Q : ValidPresentation}
    (e : SignedPresentationIso P.presentation Q.presentation) :
    NormalizationEquivalent P Q :=
  ofSubdivides (Subdivides.signedIso e)
theorem ofUnorientedIsoSymm {P Q : ValidPresentation}
    (e : UnorientedPresentationIso Q.presentation P.presentation) :
    NormalizationEquivalent P Q :=
  ofStep (.ofUnorientedIsoSymm e)
theorem symm {P Q : ValidPresentation} (h : NormalizationEquivalent P Q) :
    NormalizationEquivalent Q P :=
  Relation.EqvGen.symm P Q h
theorem trans {P Q R : ValidPresentation}
    (hPQ : NormalizationEquivalent P Q)
    (hQR : NormalizationEquivalent Q R) :
    NormalizationEquivalent P R :=
  Relation.EqvGen.trans P Q R hPQ hQR
end NormalizationEquivalent
namespace Dyck
theorem normalizationEquivalent {n : ℕ} (a : Fin n)
    (U V X : List (SurfaceCellComplex.SignedDart (Fin n)))
    (haU : a ∉ U.map edgeOfDart)
    (haV : a ∉ V.map edgeOfDart)
    (haX : a ∉ X.map edgeOfDart)
    (validSource : (source a U V X).IsSurfaceValid)
    (validTarget : (target a U V X).IsSurfaceValid) :
    NormalizationEquivalent
      ⟨source a U V X, validSource⟩
      ⟨target a U V X, validTarget⟩ :=
  NormalizationEquivalent.ofCommonSubdivision
    (hasCommonSubdivision a U V X haU haV haX)
end Dyck
namespace Crosscap
theorem normalizationEquivalent {n : ℕ} (a : Fin n)
    (X Y : List (SurfaceCellComplex.SignedDart (Fin n)))
    (haX : a ∉ X.map edgeOfDart)
    (haY : a ∉ Y.map edgeOfDart)
    (validSource : (source a X Y).IsSurfaceValid)
    (validTarget : (target a X Y).IsSurfaceValid) :
    NormalizationEquivalent
      ⟨source a X Y, validSource⟩
      ⟨target a X Y, validTarget⟩ := by
  let sourceSplit :=
    P2.split (source a X Y) (sourceCut a X Y)
  let targetSplit :=
    P2.split (target a X Y) (targetCut a X Y)
  let validSourceSplit : sourceSplit.IsSurfaceValid :=
    P2.split_isSurfaceValid (source a X Y) (sourceCut a X Y) validSource
  let validTargetSplit : targetSplit.IsSurfaceValid :=
    P2.split_isSurfaceValid (target a X Y) (targetCut a X Y) validTarget
  let P : ValidPresentation := ⟨source a X Y, validSource⟩
  let S : ValidPresentation := ⟨sourceSplit, validSourceSplit⟩
  let T : ValidPresentation := ⟨targetSplit, validTargetSplit⟩
  let Q : ValidPresentation := ⟨target a X Y, validTarget⟩
  have hPS : NormalizationEquivalent P S := by
    apply NormalizationEquivalent.ofCommonSubdivision
    refine ⟨sourceSplit, ?_, Subdivides.refl sourceSplit⟩
    exact Subdivides.p2
      (P2Subdivision.canonical _ _
        (sourceCut_isNondegenerate a X Y))
  have hST : NormalizationEquivalent S T := by
    exact NormalizationEquivalent.ofUnorientedIsoSymm
      (splitUnorientedPresentationIso a X Y haX haY)
  have hTQ : NormalizationEquivalent T Q := by
    apply NormalizationEquivalent.ofCommonSubdivision
    refine ⟨targetSplit, Subdivides.refl targetSplit, ?_⟩
    exact Subdivides.p2
      (P2Subdivision.canonical _ _
        (targetCut_isNondegenerate a X Y))
  exact hPS.trans (hST.trans hTQ)
end Crosscap
namespace P1
end P1
namespace P2
end P2
end FiniteCyclicPresentation
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ClassificationOfSurfaces.FiniteCyclicDerivedRewrites -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
namespace FiniteCyclicPresentation
open SurfaceCellComplex
namespace Dyck
@[simp]
theorem inverseWord_singleton {α : Type*} (d : SignedDart α) :
    inverseWord [d] = [d.flip] :=
  rfl
theorem oneFace_face_eq_zero {n : ℕ}
    (word : List (SignedDart (Fin n))) (f : (oneFace word).Face) :
    f = 0 := by
  change (show Fin 1 from f) = (0 : Fin 1)
  exact Fin.eq_zero _
@[simp]
theorem oneFace_boundary {n : ℕ}
    (word : List (SignedDart (Fin n))) (f : (oneFace word).Face) :
    (oneFace word).boundary f = word := by
  rw [oneFace_face_eq_zero word f]
  rfl
@[simp]
theorem oneFace_edgeMultiplicity {n : ℕ}
    (word : List (SignedDart (Fin n))) (e : Fin n) :
    (oneFace word).edgeMultiplicity e =
      (word.map edgeOfDart).count e := by
  classical
  simp [edgeMultiplicity, faceEdgeMultiplicity, oneFace]
theorem oneFace_isSurfaceValid_of_edgePerm {n : ℕ}
    {sourceWord targetWord : List (SignedDart (Fin n))}
    (hperm :
      (sourceWord.map edgeOfDart).Perm
        (targetWord.map edgeOfDart))
    (validSource : (oneFace sourceWord).IsSurfaceValid) :
    (oneFace targetWord).IsSurfaceValid := by
  classical
  have hsourceNonempty : sourceWord ≠ [] := by
    simpa using validSource.2.1 (0 : (oneFace sourceWord).Face)
  have htargetNonempty : targetWord ≠ [] := by
    intro htarget
    have hlength := hperm.length_eq
    simp only [List.length_map, htarget, List.length_nil] at hlength
    exact hsourceNonempty (List.length_eq_zero_iff.mp hlength)
  refine ⟨⟨0⟩, ?_, ?_, ?_⟩
  · intro f
    simpa using htargetNonempty
  · intro f g _h
    rw [oneFace_face_eq_zero targetWord f,
      oneFace_face_eq_zero targetWord g]
  · intro e
    rw [oneFace_edgeMultiplicity]
    rw [← hperm.count_eq e]
    simpa only [oneFace_edgeMultiplicity] using validSource.2.2.2 e
def oneFaceSignedIsoOfIsRotated {n : ℕ}
    {sourceWord targetWord : List (SignedDart (Fin n))}
    (hrotated : sourceWord.IsRotated targetWord) :
    SignedPresentationIso (oneFace sourceWord) (oneFace targetWord) where
  edgeRelabeling := EdgeRelabeling.refl _
  faceEquiv := Equiv.refl _
  boundary_rotated := by
    intro f
    rw [EdgeRelabeling.map_mapDart_refl,
      oneFace_boundary, oneFace_boundary]
    exact hrotated
def reverseEdgeRelabeling {n : ℕ} (a : Fin n) :
    EdgeRelabeling (Fin n) (Fin n) where
  edgeEquiv := Equiv.refl _
  reverse := fun e ↦ decide (e = a)
@[simp]
theorem reverseEdgeRelabeling_pos {n : ℕ} (a : Fin n) :
    (reverseEdgeRelabeling a).mapDart (.pos a) = .neg a := by
  simp [reverseEdgeRelabeling, EdgeRelabeling.mapDart]
@[simp]
theorem reverseEdgeRelabeling_neg {n : ℕ} (a : Fin n) :
    (reverseEdgeRelabeling a).mapDart (.neg a) = .pos a := by
  simp [reverseEdgeRelabeling, EdgeRelabeling.mapDart]
theorem reverseEdgeRelabeling_of_ne {n : ℕ} (a e : Fin n)
    (h : e ≠ a) (orientation : Bool) :
    (reverseEdgeRelabeling a).mapDart
        (if orientation then .neg e else .pos e) =
      if orientation then .neg e else .pos e := by
  cases orientation <;>
    simp [reverseEdgeRelabeling, EdgeRelabeling.mapDart, h]
theorem reverseEdgeRelabeling_word {n : ℕ} (a : Fin n)
    (word : List (SignedDart (Fin n)))
    (ha : a ∉ word.map edgeOfDart) :
    word.map (reverseEdgeRelabeling a).mapDart = word := by
  induction word with
  | nil =>
      rfl
  | cons d word ih =>
      have hda : edgeOfDart d ≠ a := by
        intro h
        apply ha
        simp [h]
      have htail : a ∉ word.map edgeOfDart := by
        intro h
        exact ha (by simp [h])
      rw [List.map_cons, ih htail]
      congr 1
      cases d with
      | pos e =>
          exact reverseEdgeRelabeling_of_ne a e hda false
      | neg e =>
          exact reverseEdgeRelabeling_of_ne a e hda true
abbrev negativeSource {n : ℕ} (a : Fin n)
    (U V X : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation :=
  oneFace (([.neg a] ++ U) ++ (V ++ [.pos a] ++ X))
abbrev negativeTarget {n : ℕ} (a : Fin n)
    (U V X : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation :=
  oneFace ((U ++ [.pos a]) ++ (X ++ [.neg a] ++ V))
def negativeSourceSignedIso {n : ℕ} (a : Fin n)
    (U V X : List (SignedDart (Fin n)))
    (haU : a ∉ U.map edgeOfDart)
    (haV : a ∉ V.map edgeOfDart)
    (haX : a ∉ X.map edgeOfDart) :
    SignedPresentationIso
      (negativeSource a U V X) (source a U V X) where
  edgeRelabeling := reverseEdgeRelabeling a
  faceEquiv := Equiv.refl _
  boundary_rotated := by
    intro f
    rw [oneFace_boundary, oneFace_boundary]
    simp only [List.map_append, List.map_singleton,
      reverseEdgeRelabeling_neg, reverseEdgeRelabeling_pos]
    rw [reverseEdgeRelabeling_word a U haU,
      reverseEdgeRelabeling_word a V haV,
      reverseEdgeRelabeling_word a X haX]
def negativeTargetSignedIso {n : ℕ} (a : Fin n)
    (U V X : List (SignedDart (Fin n)))
    (haU : a ∉ U.map edgeOfDart)
    (haV : a ∉ V.map edgeOfDart)
    (haX : a ∉ X.map edgeOfDart) :
    SignedPresentationIso
      (negativeTarget a U V X) (target a U V X) where
  edgeRelabeling := reverseEdgeRelabeling a
  faceEquiv := Equiv.refl _
  boundary_rotated := by
    intro f
    rw [oneFace_boundary, oneFace_boundary]
    simp only [List.map_append, List.map_singleton,
      reverseEdgeRelabeling_pos, reverseEdgeRelabeling_neg]
    rw [reverseEdgeRelabeling_word a U haU,
      reverseEdgeRelabeling_word a X haX,
      reverseEdgeRelabeling_word a V haV]
theorem negativeNormalizationEquivalent {n : ℕ} (a : Fin n)
    (U V X : List (SignedDart (Fin n)))
    (haU : a ∉ U.map edgeOfDart)
    (haV : a ∉ V.map edgeOfDart)
    (haX : a ∉ X.map edgeOfDart)
    (validSource : (negativeSource a U V X).IsSurfaceValid)
    (validTarget : (negativeTarget a U V X).IsSurfaceValid) :
    NormalizationEquivalent
      ⟨negativeSource a U V X, validSource⟩
      ⟨negativeTarget a U V X, validTarget⟩ := by
  let sourceIso := negativeSourceSignedIso a U V X haU haV haX
  let targetIso := negativeTargetSignedIso a U V X haU haV haX
  let validPositiveSource : (source a U V X).IsSurfaceValid :=
    sourceIso.isSurfaceValid validSource
  let validPositiveTarget : (target a U V X).IsSurfaceValid :=
    targetIso.isSurfaceValid validTarget
  exact
    (NormalizationEquivalent.ofSignedIso sourceIso).trans
      ((normalizationEquivalent a U V X haU haV haX
          validPositiveSource validPositiveTarget).trans
        (NormalizationEquivalent.ofSignedIso targetIso).symm)
end Dyck
namespace Crosscap
theorem target_isSurfaceValid {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n)))
    (validSource : (source a X Y).IsSurfaceValid) :
    (target a X Y).IsSurfaceValid := by
  apply Dyck.oneFace_isSurfaceValid_of_edgePerm ?_ validSource
  rw [List.perm_iff_count]
  intro e
  simp only [List.map_append, List.map_singleton, edgeOfDart,
    map_edgeOfDart_inverseWord, List.count_append, List.count_cons,
    List.count_nil, List.count_reverse]
  omega
abbrev negativeSource {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation :=
  Dyck.oneFace (([.neg a] ++ X) ++ ([.neg a] ++ Y))
abbrev negativeTarget {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation :=
  Dyck.oneFace ((X ++ [.neg a]) ++ ([.neg a] ++ inverseWord Y))
theorem negativeTarget_isSurfaceValid {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n)))
    (validSource : (negativeSource a X Y).IsSurfaceValid) :
    (negativeTarget a X Y).IsSurfaceValid := by
  apply Dyck.oneFace_isSurfaceValid_of_edgePerm ?_ validSource
  rw [List.perm_iff_count]
  intro e
  simp only [List.map_append, List.map_singleton, edgeOfDart,
    map_edgeOfDart_inverseWord, List.count_append, List.count_cons,
    List.count_nil, List.count_reverse]
  omega
def negativeSourceSignedIso {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n)))
    (haX : a ∉ X.map edgeOfDart)
    (haY : a ∉ Y.map edgeOfDart) :
    SignedPresentationIso
      (negativeSource a X Y) (source a X Y) where
  edgeRelabeling := Dyck.reverseEdgeRelabeling a
  faceEquiv := Equiv.refl _
  boundary_rotated := by
    intro f
    rw [Dyck.oneFace_boundary, Dyck.oneFace_boundary]
    simp only [List.map_append, List.map_singleton,
      Dyck.reverseEdgeRelabeling_neg]
    rw [Dyck.reverseEdgeRelabeling_word a X haX,
      Dyck.reverseEdgeRelabeling_word a Y haY]
def negativeTargetSignedIso {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n)))
    (haX : a ∉ X.map edgeOfDart)
    (haY : a ∉ Y.map edgeOfDart) :
    SignedPresentationIso
      (negativeTarget a X Y) (target a X Y) where
  edgeRelabeling := Dyck.reverseEdgeRelabeling a
  faceEquiv := Equiv.refl _
  boundary_rotated := by
    intro f
    rw [Dyck.oneFace_boundary, Dyck.oneFace_boundary]
    simp only [List.map_append, List.map_singleton,
      Dyck.reverseEdgeRelabeling_neg]
    rw [Dyck.reverseEdgeRelabeling_word a X haX,
      Dyck.reverseEdgeRelabeling_word a (inverseWord Y) (by
        simpa [map_edgeOfDart_inverseWord] using haY)]
theorem negativeNormalizationEquivalent {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n)))
    (haX : a ∉ X.map edgeOfDart)
    (haY : a ∉ Y.map edgeOfDart)
    (validSource : (negativeSource a X Y).IsSurfaceValid)
    (validTarget : (negativeTarget a X Y).IsSurfaceValid) :
    NormalizationEquivalent
      ⟨negativeSource a X Y, validSource⟩
      ⟨negativeTarget a X Y, validTarget⟩ := by
  let sourceIso := negativeSourceSignedIso a X Y haX haY
  let targetIso := negativeTargetSignedIso a X Y haX haY
  let validPositiveSource : (source a X Y).IsSurfaceValid :=
    sourceIso.isSurfaceValid validSource
  let validPositiveTarget : (target a X Y).IsSurfaceValid :=
    targetIso.isSurfaceValid validTarget
  exact
    (NormalizationEquivalent.ofSignedIso sourceIso).trans
      ((normalizationEquivalent a X Y haX haY
          validPositiveSource validPositiveTarget).trans
        (NormalizationEquivalent.ofSignedIso targetIso).symm)
abbrev adjacentSource {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation :=
  Dyck.oneFace ([.pos a, .pos a] ++ X ++ Y)
abbrev adjacentTarget {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation :=
  source a Y (inverseWord X)
theorem adjacentTarget_isSurfaceValid {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n)))
    (validSource : (adjacentSource a X Y).IsSurfaceValid) :
    (adjacentTarget a X Y).IsSurfaceValid := by
  apply Dyck.oneFace_isSurfaceValid_of_edgePerm ?_ validSource
  rw [List.perm_iff_count]
  intro e
  simp only [List.map_append, List.map_cons, List.map_nil, edgeOfDart,
    map_edgeOfDart_inverseWord, List.count_append, List.count_cons,
    List.count_nil, List.count_reverse]
  omega
theorem adjacentSource_isRotated_target {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    (adjacentSource a X Y).boundary 0 |>.IsRotated
      ((target a Y (inverseWord X)).boundary 0) := by
  simp only [adjacentSource, target, Dyck.oneFace_boundary_zero,
    inverseWord_inverseWord]
  convert
    (List.isRotated_append
      (l := [SignedDart.pos a, SignedDart.pos a] ++ X)
      (l' := Y)) using 1
  all_goals simp only [List.nil_append, List.cons_append,
    List.append_assoc]
theorem adjacentNormalizationEquivalent {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n)))
    (haX : a ∉ X.map edgeOfDart)
    (haY : a ∉ Y.map edgeOfDart)
    (validSource : (adjacentSource a X Y).IsSurfaceValid)
    (validTarget : (adjacentTarget a X Y).IsSurfaceValid) :
    NormalizationEquivalent
      ⟨adjacentSource a X Y, validSource⟩
      ⟨adjacentTarget a X Y, validTarget⟩ := by
  let rotation :=
    Dyck.oneFaceSignedIsoOfIsRotated
      (adjacentSource_isRotated_target a X Y)
  let validGenericTarget :
      (target a Y (inverseWord X)).IsSurfaceValid :=
    rotation.isSurfaceValid validSource
  have hRotate :
      NormalizationEquivalent
        ⟨adjacentSource a X Y, validSource⟩
        ⟨target a Y (inverseWord X), validGenericTarget⟩ :=
    NormalizationEquivalent.ofSignedIso rotation
  have haInverseX : a ∉ (inverseWord X).map edgeOfDart := by
    simpa [map_edgeOfDart_inverseWord] using haX
  have hCrosscap :
      NormalizationEquivalent
        ⟨source a Y (inverseWord X), validTarget⟩
        ⟨target a Y (inverseWord X), validGenericTarget⟩ :=
    normalizationEquivalent a Y (inverseWord X)
      haY haInverseX validTarget validGenericTarget
  exact hRotate.trans hCrosscap.symm
end Crosscap
namespace Handle
end Handle
namespace HandleToCrosscaps
private structure RewriteCertificate (P Q : FiniteCyclicPresentation) : Prop where
  target_isSurfaceValid : P.IsSurfaceValid → Q.IsSurfaceValid
  normalizationEquivalent :
    ∀ (validP : P.IsSurfaceValid) (validQ : Q.IsSurfaceValid),
      NormalizationEquivalent ⟨P, validP⟩ ⟨Q, validQ⟩
private theorem RewriteCertificate.trans {P Q R : FiniteCyclicPresentation}
    (hPQ : RewriteCertificate P Q) (hQR : RewriteCertificate Q R) :
    RewriteCertificate P R where
  target_isSurfaceValid validP := hQR.target_isSurfaceValid (hPQ.target_isSurfaceValid validP)
  normalizationEquivalent validP validR := by
    let validQ := hPQ.target_isSurfaceValid validP
    exact (hPQ.normalizationEquivalent validP validQ).trans
      (hQR.normalizationEquivalent validQ validR)
private theorem negativeCrosscap_rewriteCertificate {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n)))
    (haX : a ∉ X.map edgeOfDart) (haY : a ∉ Y.map edgeOfDart) :
    RewriteCertificate (Crosscap.negativeSource a X Y) (Crosscap.negativeTarget a X Y) := by
  constructor
  · exact Crosscap.negativeTarget_isSurfaceValid a X Y
  · exact Crosscap.negativeNormalizationEquivalent a X Y haX haY
private theorem crosscap_rewriteCertificate {n : ℕ} (a : Fin n)
    (X Y : List (SignedDart (Fin n)))
    (haX : a ∉ X.map edgeOfDart) (haY : a ∉ Y.map edgeOfDart) :
    RewriteCertificate (Crosscap.source a X Y) (Crosscap.target a X Y) := by
  constructor
  · exact Crosscap.target_isSurfaceValid a X Y
  · exact Crosscap.normalizationEquivalent a X Y haX haY
abbrev source {n : ℕ} (a b c : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation :=
  Crosscap.adjacentSource a
    (X ++ [.pos b, .pos c]) ([.neg b, .neg c] ++ Y)
abbrev afterFirst {n : ℕ} (a b c : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation :=
  Crosscap.adjacentTarget a
    (X ++ [.pos b, .pos c]) ([.neg b, .neg c] ++ Y)
abbrev secondSource {n : ℕ} (a b c : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation :=
  Crosscap.negativeSource b
    ([.neg c] ++ Y ++ [.pos a] ++ [.neg c])
    (inverseWord X ++ [.pos a])
abbrev afterSecond {n : ℕ} (a b c : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation :=
  Crosscap.negativeTarget b
    ([.neg c] ++ Y ++ [.pos a] ++ [.neg c])
    (inverseWord X ++ [.pos a])
abbrev thirdSource {n : ℕ} (a b c : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation :=
  Crosscap.negativeSource c
    (Y ++ [.pos a])
    ([.neg b, .neg b, .neg a] ++ X)
abbrev afterThird {n : ℕ} (a b c : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation :=
  Crosscap.negativeTarget c
    (Y ++ [.pos a])
    ([.neg b, .neg b, .neg a] ++ X)
abbrev fourthSource {n : ℕ} (a b c : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation :=
  Crosscap.source a
    ([.pos b, .pos b] ++ Y)
    ([.neg c, .neg c] ++ inverseWord X)
abbrev target {n : ℕ} (a b c : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation :=
  Crosscap.target a
    ([.pos b, .pos b] ++ Y)
    ([.neg c, .neg c] ++ inverseWord X)
theorem afterFirst_isRotated_secondSource {n : ℕ} (a b c : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    (afterFirst a b c X Y).boundary 0 |>.IsRotated
      ((secondSource a b c X Y).boundary 0) := by
  simp only [afterFirst, secondSource, Crosscap.adjacentTarget,
    Crosscap.source, Crosscap.negativeSource,
    Dyck.oneFace_boundary_zero, inverseWord_append]
  convert
    (List.isRotated_append
      (l := [SignedDart.pos a])
      (l' := [SignedDart.neg b, SignedDart.neg c] ++ Y ++
        [SignedDart.pos a, SignedDart.neg c, SignedDart.neg b] ++
        inverseWord X)) using 1
  all_goals simp only [inverseWord, SignedDart.flip, List.reverse_cons,
    List.reverse_nil, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, List.append_assoc]
theorem afterSecond_isRotated_thirdSource {n : ℕ} (a b c : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    (afterSecond a b c X Y).boundary 0 |>.IsRotated
      ((thirdSource a b c X Y).boundary 0) := by
  simpa only [afterSecond, thirdSource, Crosscap.negativeTarget,
    Crosscap.negativeSource, Dyck.oneFace_boundary_zero,
    inverseWord_append, inverseWord_inverseWord,
    Dyck.inverseWord_singleton, SignedDart.flip,
    List.cons_append, List.nil_append, List.append_assoc] using
      (List.IsRotated.refl ((thirdSource a b c X Y).boundary 0))
theorem afterThird_isRotated_fourthSource {n : ℕ} (a b c : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    (afterThird a b c X Y).boundary 0 |>.IsRotated
      ((fourthSource a b c X Y).boundary 0) := by
  simp only [afterThird, fourthSource, Crosscap.negativeTarget,
    Crosscap.source, Dyck.oneFace_boundary_zero, inverseWord_append]
  convert
    (List.isRotated_append
      (l := Y ++ [SignedDart.pos a, SignedDart.neg c,
        SignedDart.neg c] ++ inverseWord X)
      (l' := [SignedDart.pos a, SignedDart.pos b,
        SignedDart.pos b])) using 1
  all_goals simp only [inverseWord, SignedDart.flip, List.reverse_cons,
    List.reverse_nil, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, List.append_assoc]
theorem target_boundary_isRotated_crosscaps {n : ℕ} (a b c : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    (target a b c X Y).boundary 0 |>.IsRotated
      ([.pos a, .pos a] ++ X ++
        [.pos c, .pos c, .pos b, .pos b] ++ Y) := by
  simp only [target, Crosscap.target, Dyck.oneFace_boundary_zero,
    inverseWord_append, inverseWord_inverseWord]
  convert
    (List.isRotated_append
      (l := [SignedDart.pos b, SignedDart.pos b] ++ Y)
      (l' := [SignedDart.pos a, SignedDart.pos a] ++ X ++
        [SignedDart.pos c, SignedDart.pos c])) using 1
  all_goals simp only [inverseWord, SignedDart.flip, List.reverse_cons,
    List.reverse_nil, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, List.append_assoc]
private theorem first_rewriteCertificate {n : ℕ} (a b c : Fin n)
    (X Y : List (SignedDart (Fin n)))
    (hab : a ≠ b) (hac : a ≠ c)
    (haX : a ∉ X.map edgeOfDart) (haY : a ∉ Y.map edgeOfDart) :
    RewriteCertificate (source a b c X Y) (afterFirst a b c X Y) := by
  have haFirstX :
      a ∉ (X ++ [SignedDart.pos b, SignedDart.pos c]).map edgeOfDart := by
    simp [edgeOfDart, haX, hab, hac]
  have haFirstY :
      a ∉ ([SignedDart.neg b, SignedDart.neg c] ++ Y).map edgeOfDart := by
    simp [edgeOfDart, hab, hac, haY]
  constructor
  · exact Crosscap.adjacentTarget_isSurfaceValid a
      (X ++ [.pos b, .pos c]) ([.neg b, .neg c] ++ Y)
  · intro validP validQ
    exact Crosscap.adjacentNormalizationEquivalent a
      (X ++ [.pos b, .pos c]) ([.neg b, .neg c] ++ Y)
      haFirstX haFirstY validP validQ
private theorem first_rotationCertificate {n : ℕ} (a b c : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    RewriteCertificate (afterFirst a b c X Y) (secondSource a b c X Y) := by
  let rotation :=
    Dyck.oneFaceSignedIsoOfIsRotated
      (afterFirst_isRotated_secondSource a b c X Y)
  constructor
  · exact rotation.isSurfaceValid
  · intro _ _
    exact NormalizationEquivalent.ofSignedIso rotation
private theorem second_rotationCertificate {n : ℕ} (a b c : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    RewriteCertificate (afterSecond a b c X Y) (thirdSource a b c X Y) := by
  let rotation :=
    Dyck.oneFaceSignedIsoOfIsRotated
      (afterSecond_isRotated_thirdSource a b c X Y)
  constructor
  · exact rotation.isSurfaceValid
  · intro _ _
    exact NormalizationEquivalent.ofSignedIso rotation
private theorem third_rotationCertificate {n : ℕ} (a b c : Fin n)
    (X Y : List (SignedDart (Fin n))) :
    RewriteCertificate (afterThird a b c X Y) (fourthSource a b c X Y) := by
  let rotation :=
    Dyck.oneFaceSignedIsoOfIsRotated
      (afterThird_isRotated_fourthSource a b c X Y)
  constructor
  · exact rotation.isSurfaceValid
  · intro _ _
    exact NormalizationEquivalent.ofSignedIso rotation
theorem normalizationEquivalent {n : ℕ} (a b c : Fin n)
    (X Y : List (SignedDart (Fin n)))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haX : a ∉ X.map edgeOfDart) (haY : a ∉ Y.map edgeOfDart)
    (hbX : b ∉ X.map edgeOfDart) (hbY : b ∉ Y.map edgeOfDart)
    (hcX : c ∉ X.map edgeOfDart) (hcY : c ∉ Y.map edgeOfDart)
    (validSource : (source a b c X Y).IsSurfaceValid)
    (validTarget : (target a b c X Y).IsSurfaceValid) :
    NormalizationEquivalent
      ⟨source a b c X Y, validSource⟩
      ⟨target a b c X Y, validTarget⟩ := by
  have hbSecondX :
      b ∉ ([SignedDart.neg c] ++ Y ++
        [SignedDart.pos a] ++ [SignedDart.neg c]).map edgeOfDart := by
    simp [edgeOfDart, hbc, hbY, hab.symm]
  have hbSecondY :
      b ∉ (inverseWord X ++ [SignedDart.pos a]).map edgeOfDart := by
    simp [map_edgeOfDart_inverseWord, hbX, edgeOfDart, hab.symm]
  have hcThirdX :
      c ∉ (Y ++ [SignedDart.pos a]).map edgeOfDart := by
    simp [hcY, edgeOfDart, hac.symm]
  have hcThirdY :
      c ∉ ([SignedDart.neg b, SignedDart.neg b,
        SignedDart.neg a] ++ X).map edgeOfDart := by
    simp [edgeOfDart, hbc.symm, hac.symm, hcX]
  have haFourthX :
      a ∉ ([SignedDart.pos b, SignedDart.pos b] ++ Y).map edgeOfDart := by
    simp [edgeOfDart, hab, haY]
  have haFourthY :
      a ∉ ([SignedDart.neg c, SignedDart.neg c] ++
        inverseWord X).map edgeOfDart := by
    simp [edgeOfDart, hac, map_edgeOfDart_inverseWord, haX]
  let chain₁ :=
    (first_rewriteCertificate a b c X Y hab hac haX haY).trans
      (first_rotationCertificate a b c X Y)
  let chain₂ := chain₁.trans
    (negativeCrosscap_rewriteCertificate b
      ([.neg c] ++ Y ++ [.pos a] ++ [.neg c])
      (inverseWord X ++ [.pos a]) hbSecondX hbSecondY)
  let chain₃ := chain₂.trans (second_rotationCertificate a b c X Y)
  let chain₄ := chain₃.trans
    (negativeCrosscap_rewriteCertificate c
      (Y ++ [.pos a]) ([.neg b, .neg b, .neg a] ++ X)
      hcThirdX hcThirdY)
  let chain₅ := chain₄.trans (third_rotationCertificate a b c X Y)
  let chain := chain₅.trans
    (crosscap_rewriteCertificate a
      ([.pos b, .pos b] ++ Y) ([.neg c, .neg c] ++ inverseWord X)
      haFourthX haFourthY)
  exact chain.normalizationEquivalent validSource validTarget
end HandleToCrosscaps
namespace LoopGrouping
abbrev source {n : ℕ} (a : Fin n)
    (H X V : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation :=
  Dyck.oneFace (([.pos a] ++ H) ++ ([.neg a] ++ X ++ V))
abbrev rotatedSource {n : ℕ} (a : Fin n)
    (H X V : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation :=
  Dyck.negativeSource a X V H
abbrev target {n : ℕ} (a : Fin n)
    (H X V : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation :=
  Dyck.negativeTarget a X V H
theorem source_isRotated_rotatedSource {n : ℕ} (a : Fin n)
    (H X V : List (SignedDart (Fin n))) :
    (source a H X V).boundary 0 |>.IsRotated
      ((rotatedSource a H X V).boundary 0) := by
  simp only [source, rotatedSource, Dyck.negativeSource,
    Dyck.oneFace_boundary_zero]
  convert
    (List.isRotated_append
      (l := [SignedDart.pos a] ++ H)
      (l' := [SignedDart.neg a] ++ X ++ V)) using 1
  all_goals simp only [List.cons_append, List.append_assoc]
theorem target_boundary_isRotated_grouped {n : ℕ} (a : Fin n)
    (H X V : List (SignedDart (Fin n))) :
    (target a H X V).boundary 0 |>.IsRotated
      ([.pos a] ++ H ++ [.neg a] ++ V ++ X) := by
  simp only [target, Dyck.negativeTarget, Dyck.oneFace_boundary_zero]
  convert
    (List.isRotated_append
      (l := X)
      (l' := [SignedDart.pos a] ++ H ++
        [SignedDart.neg a] ++ V)) using 1
  all_goals simp only [List.cons_append, List.append_assoc]
theorem normalizationEquivalent {n : ℕ} (a : Fin n)
    (H X V : List (SignedDart (Fin n)))
    (haH : a ∉ H.map edgeOfDart)
    (haX : a ∉ X.map edgeOfDart)
    (haV : a ∉ V.map edgeOfDart)
    (validSource : (source a H X V).IsSurfaceValid)
    (validTarget : (target a H X V).IsSurfaceValid) :
    NormalizationEquivalent
      ⟨source a H X V, validSource⟩
      ⟨target a H X V, validTarget⟩ := by
  let rotation :=
    Dyck.oneFaceSignedIsoOfIsRotated
      (source_isRotated_rotatedSource a H X V)
  let validRotatedSource : (rotatedSource a H X V).IsSurfaceValid :=
    rotation.isSurfaceValid validSource
  have hRotate :
      NormalizationEquivalent
        ⟨source a H X V, validSource⟩
        ⟨rotatedSource a H X V, validRotatedSource⟩ :=
    NormalizationEquivalent.ofSignedIso rotation
  have hDyck :
      NormalizationEquivalent
        ⟨rotatedSource a H X V, validRotatedSource⟩
        ⟨target a H X V, validTarget⟩ :=
    Dyck.negativeNormalizationEquivalent a X V H
      haX haV haH validRotatedSource validTarget
  exact hRotate.trans hDyck
end LoopGrouping
end FiniteCyclicPresentation
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ClassificationOfSurfaces.FiniteCyclicNormalizationResult -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
namespace FiniteCyclicPresentation
open SurfaceCellComplex
noncomputable def canonicalValidPresentation
    (N : NormalForm) (hN : N.IsEvalAdmissible) :
    ValidPresentation :=
  ⟨N.canonicalPresentation, N.canonicalPresentation_isSurfaceValid hN⟩
@[simp]
theorem canonicalValidPresentation_presentation
    (N : NormalForm) (hN : N.IsEvalAdmissible) :
    (canonicalValidPresentation N hN).presentation =
      N.canonicalPresentation :=
  rfl
structure NormalizationResult (P : ValidPresentation) where
  normalForm : NormalForm
  admissible : normalForm.IsEvalAdmissible
  equivalent :
    NormalizationEquivalent P
      (canonicalValidPresentation normalForm admissible)
namespace NormalizationResult
noncomputable def canonical
    (N : NormalForm) (hN : N.IsEvalAdmissible) :
    NormalizationResult (canonicalValidPresentation N hN) where
  normalForm := N
  admissible := hN
  equivalent := NormalizationEquivalent.refl _
noncomputable def ofEquivalent
    {P Q : ValidPresentation}
    (hPQ : NormalizationEquivalent P Q)
    (result : NormalizationResult Q) :
    NormalizationResult P where
  normalForm := result.normalForm
  admissible := result.admissible
  equivalent := hPQ.trans result.equivalent
noncomputable def ofSignedIso
    {P Q : ValidPresentation}
    (e : SignedPresentationIso P.presentation Q.presentation)
    (result : NormalizationResult Q) :
    NormalizationResult P :=
  result.ofEquivalent (NormalizationEquivalent.ofSignedIso e)
end NormalizationResult
namespace Cancellation
end Cancellation
end FiniteCyclicPresentation
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ClassificationOfSurfaces.FiniteCyclicWordReductionCore -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
namespace FiniteCyclicPresentation
open SurfaceCellComplex
namespace WordReduction
noncomputable def oneFaceSignedIsoToOfOneFaceWordRelabeling {n : ℕ}
    {Edge : Type} [Fintype Edge]
    (sourceWord : List (SignedDart (Fin n)))
    (typedWord : List (SignedDart Edge))
    (edgeRelabeling : EdgeRelabeling (Fin n) Edge)
    (rotated :
      (sourceWord.map edgeRelabeling.mapDart).IsRotated
        typedWord) :
    SignedPresentationIso
      (Dyck.oneFace sourceWord)
      (ofOneFaceWord typedWord) where
  edgeRelabeling :=
    edgeRelabeling.trans
      (EdgeRelabeling.ofEquiv (Fintype.equivFin Edge))
  faceEquiv := Equiv.refl _
  boundary_rotated := by
    intro f
    rw [Dyck.oneFace_boundary, ofOneFaceWord_boundary,
      EdgeRelabeling.map_mapDart_trans,
      EdgeRelabeling.map_mapDart_ofEquiv]
    exact rotated.map
      (SignedDart.mapEquiv (Fintype.equivFin Edge))
noncomputable def orientableNormalizationResultOfSignedRotated
    {k p n : ℕ}
    (sourceWord : List (SignedDart (Fin k)))
    (edgeRelabeling :
      EdgeRelabeling (Fin k)
        (NormalForm.OrientableEdge p n))
    (rotated :
      (sourceWord.map edgeRelabeling.mapDart).IsRotated
        (NormalForm.orientableBoundaryWord p n))
    (valid : (Dyck.oneFace sourceWord).IsSurfaceValid)
    (admissible : (NormalForm.orientable p n).IsEvalAdmissible) :
    NormalizationResult ⟨Dyck.oneFace sourceWord, valid⟩ :=
  (NormalizationResult.canonical
      (NormalForm.orientable p n) admissible).ofSignedIso
    (oneFaceSignedIsoToOfOneFaceWordRelabeling
      sourceWord (NormalForm.orientableBoundaryWord p n)
      edgeRelabeling rotated)
noncomputable def nonOrientableNormalizationResultOfSignedRotated
    {k p n : ℕ}
    (sourceWord : List (SignedDart (Fin k)))
    (edgeRelabeling :
      EdgeRelabeling (Fin k)
        (NormalForm.NonOrientableEdge p n))
    (rotated :
      (sourceWord.map edgeRelabeling.mapDart).IsRotated
        (NormalForm.nonOrientableBoundaryWord p n))
    (valid : (Dyck.oneFace sourceWord).IsSurfaceValid)
    (admissible :
      (NormalForm.nonOrientable p n).IsEvalAdmissible) :
    NormalizationResult ⟨Dyck.oneFace sourceWord, valid⟩ :=
  (NormalizationResult.canonical
      (NormalForm.nonOrientable p n) admissible).ofSignedIso
    (oneFaceSignedIsoToOfOneFaceWordRelabeling
      sourceWord (NormalForm.nonOrientableBoundaryWord p n)
      edgeRelabeling rotated)
namespace CancellationResult
end CancellationResult
namespace Pairing
def dart {α : Type*} (a : α) : Bool → SignedDart α
  | false => .pos a
  | true => .neg a
def signedRelabeling {α β : Type*}
    (edgeEquiv : α ≃ β) (reverse : α → Bool) :
    EdgeRelabeling α β where
  edgeEquiv := edgeEquiv
  reverse := reverse
@[simp]
theorem edgeOfDart_dart {α : Type*} (a : α) (negative : Bool) :
    edgeOfDart (dart a negative) = a := by
  cases negative <;> rfl
@[simp]
theorem signedRelabeling_mapDart_dart_self {α β : Type*}
    (edgeEquiv : α ≃ β) (reverse : α → Bool)
    (a : α) :
    (signedRelabeling edgeEquiv reverse).mapDart
        (dart a (reverse a)) =
      .pos (edgeEquiv a) := by
  cases hnegative : reverse a <;>
    simp [signedRelabeling, EdgeRelabeling.mapDart,
      dart, hnegative]
@[simp]
theorem signedRelabeling_mapDart_dart_not_self {α β : Type*}
    (edgeEquiv : α ≃ β) (reverse : α → Bool)
    (a : α) :
    (signedRelabeling edgeEquiv reverse).mapDart
        (dart a (!(reverse a))) =
      .neg (edgeEquiv a) := by
  cases hnegative : reverse a <;>
    simp [signedRelabeling, EdgeRelabeling.mapDart,
      dart, hnegative]
def boundaryLoopWord {α : Type*}
    (carrier hole : α)
    (carrierNegative holeNegative : Bool) :
    List (SignedDart α) :=
  [dart carrier carrierNegative,
    dart hole holeNegative,
    dart carrier (!carrierNegative)]
theorem map_boundaryLoopWord_normalized {α β : Type*}
    (edgeEquiv : α ≃ β) (reverse : α → Bool)
    (carrier hole : α)
    (carrierNegative holeNegative : Bool)
    (hcarrier : reverse carrier = carrierNegative)
    (hhole : reverse hole = holeNegative) :
    (boundaryLoopWord carrier hole
        carrierNegative holeNegative).map
          (signedRelabeling edgeEquiv reverse).mapDart =
      [.pos (edgeEquiv carrier), .pos (edgeEquiv hole),
        .neg (edgeEquiv carrier)] := by
  subst carrierNegative
  subst holeNegative
  simp [boundaryLoopWord]
namespace ResidualPairReductionTrace
end ResidualPairReductionTrace
namespace ResidualPairReduction
end ResidualPairReduction
namespace ActionablePairReductionFeature
end ActionablePairReductionFeature
inductive ExtractedBlock (n : ℕ)
  | boundary (a : Fin n) (negative : Bool)
  | crosscap (a : Fin n) (negative : Bool)
  | handle (a b : Fin n)
namespace ExtractedBlock
def word {n : ℕ} : ExtractedBlock n →
    List (SignedDart (Fin n))
  | .boundary a negative => [dart a negative]
  | .crosscap a negative =>
      [dart a negative, dart a negative]
  | .handle a b =>
      [.pos a, .pos b, .neg a, .neg b]
theorem map_word_crosscap_normalized {n : ℕ} {Edge : Type*}
    (edgeEquiv : Fin n ≃ Edge) (reverse : Fin n → Bool)
    (a : Fin n) (negative : Bool)
    (horientation : reverse a = negative) :
    ((crosscap a negative).word.map
        (signedRelabeling edgeEquiv reverse).mapDart) =
      [.pos (edgeEquiv a), .pos (edgeEquiv a)] := by
  subst negative
  simp [word]
theorem map_word_handle_normalized {n : ℕ} {Edge : Type*}
    (edgeEquiv : Fin n ≃ Edge) (reverse : Fin n → Bool)
    (a b : Fin n)
    (ha : reverse a = false) (hb : reverse b = false) :
    ((handle a b).word.map
        (signedRelabeling edgeEquiv reverse).mapDart) =
      [.pos (edgeEquiv a), .pos (edgeEquiv b),
        .neg (edgeEquiv a), .neg (edgeEquiv b)] := by
  simp [word, signedRelabeling,
    EdgeRelabeling.mapDart, ha, hb]
end ExtractedBlock
inductive CompletedBlock (n : ℕ)
  | crosscap (a : Fin n) (negative : Bool)
  | handle (a b : Fin n)
  | boundary (carrier hole : Fin n)
      (carrierNegative holeNegative : Bool)
namespace CompletedBlock
def word {n : ℕ} : CompletedBlock n →
    List (SignedDart (Fin n))
  | .crosscap a negative =>
      [dart a negative, dart a negative]
  | .handle a b =>
      [.pos a, .pos b, .neg a, .neg b]
  | .boundary carrier hole carrierNegative holeNegative =>
      boundaryLoopWord carrier hole
        carrierNegative holeNegative
def edges {n : ℕ} : CompletedBlock n → List (Fin n)
  | .crosscap a _ => [a]
  | .handle a b => [a, b]
  | .boundary carrier hole _ _ => [carrier, hole, carrier]
def names {n : ℕ} : CompletedBlock n → List (Fin n)
  | .crosscap a _ => [a]
  | .handle a b => [a, b]
  | .boundary carrier hole _ _ => [carrier, hole]
@[simp]
theorem mem_map_edgeOfDart_word_iff {n : ℕ}
    (block : CompletedBlock n) (a : Fin n) :
    a ∈ block.word.map edgeOfDart ↔ a ∈ block.edges := by
  cases block with
  | crosscap edge negative =>
      cases negative <;> simp [word, edges]
  | handle first second =>
      simp [word, edges]
      tauto
  | boundary carrier hole carrierNegative holeNegative =>
      cases carrierNegative <;>
        cases holeNegative <;>
          simp [word, edges, boundaryLoopWord]
@[simp]
theorem mem_names_iff_mem_edges {n : ℕ}
    (block : CompletedBlock n) (a : Fin n) :
    a ∈ block.names ↔ a ∈ block.edges := by
  cases block <;> simp [names, edges] ; tauto
def sequenceWord {n : ℕ} (blocks : List (CompletedBlock n)) :
    List (SignedDart (Fin n)) :=
  (blocks.map word).flatten
@[simp]
theorem sequenceWord_cons {n : ℕ}
    (block : CompletedBlock n)
    (blocks : List (CompletedBlock n)) :
    sequenceWord (block :: blocks) =
      block.word ++ sequenceWord blocks := by
  simp [sequenceWord]
@[simp]
theorem sequenceWord_append {n : ℕ}
    (left right : List (CompletedBlock n)) :
    sequenceWord (left ++ right) =
      sequenceWord left ++ sequenceWord right := by
  simp [sequenceWord]
def sequenceNames {n : ℕ}
    (blocks : List (CompletedBlock n)) :
    List (Fin n) :=
  (blocks.map names).flatten
@[simp]
theorem sequenceNames_cons {n : ℕ}
    (block : CompletedBlock n)
    (blocks : List (CompletedBlock n)) :
    sequenceNames (block :: blocks) =
      block.names ++ sequenceNames blocks := by
  simp [sequenceNames]
def crosscapCount {n : ℕ} :
    List (CompletedBlock n) → ℕ
  | [] => 0
  | .crosscap _ _ :: blocks => 1 + crosscapCount blocks
  | _ :: blocks => crosscapCount blocks
def handleCount {n : ℕ} :
    List (CompletedBlock n) → ℕ
  | [] => 0
  | .handle _ _ :: blocks => 1 + handleCount blocks
  | _ :: blocks => handleCount blocks
def boundaryCount {n : ℕ} :
    List (CompletedBlock n) → ℕ
  | [] => 0
  | .boundary _ _ _ _ :: blocks =>
      1 + boundaryCount blocks
  | _ :: blocks => boundaryCount blocks
def normalForm {n : ℕ}
    (blocks : List (CompletedBlock n)) : NormalForm :=
  if crosscapCount blocks = 0 then
    .orientable (handleCount blocks) (boundaryCount blocks)
  else
    .nonOrientable
      (crosscapCount blocks + 2 * handleCount blocks)
      (boundaryCount blocks)
theorem count_sum_eq_length {n : ℕ}
    (blocks : List (CompletedBlock n)) :
    boundaryCount blocks + crosscapCount blocks +
        handleCount blocks =
      blocks.length := by
  induction blocks with
  | nil =>
      rfl
  | cons block blocks ih =>
      cases block <;>
        simp only [boundaryCount, crosscapCount,
          handleCount, List.length_cons] at ih ⊢ <;>
        omega
theorem normalForm_isEvalAdmissible_of_ne_nil {n : ℕ}
    (blocks : List (CompletedBlock n))
    (hne : blocks ≠ []) :
    (normalForm blocks).IsEvalAdmissible := by
  have hlength : 0 < blocks.length :=
    List.length_pos_iff_ne_nil.mpr hne
  have hsum := count_sum_eq_length blocks
  simp only [normalForm]
  split_ifs with hcrosscap
  · change 1 ≤ handleCount blocks ∨
      1 ≤ boundaryCount blocks
    rw [hcrosscap] at hsum
    omega
  · change
      1 ≤ crosscapCount blocks +
        2 * handleCount blocks
    omega
end CompletedBlock
namespace BoundaryBlockCommute
end BoundaryBlockCommute
namespace BoundarySingletonClosure
end BoundarySingletonClosure
namespace BoundaryAtomRotate
end BoundaryAtomRotate
namespace CrosscapBlockCommute
end CrosscapBlockCommute
namespace HandleBlockCommute
end HandleBlockCommute
namespace BoundaryPairContraction
end BoundaryPairContraction
namespace BoundaryEnvelope
end BoundaryEnvelope
namespace ProtectedAtom
end ProtectedAtom
namespace ReductionToken
end ReductionToken
end Pairing
end WordReduction
end FiniteCyclicPresentation
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ClassificationOfSurfaces.FiniteCyclicWordReduction -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
namespace FiniteCyclicPresentation
open SurfaceCellComplex
namespace WordReduction
namespace Pairing
namespace MarkedExecutionState
end MarkedExecutionState
namespace ActionablePairReductionFeature
end ActionablePairReductionFeature
namespace MarkedActionablePairReductionFeature
end MarkedActionablePairReductionFeature
namespace MarkedCancellablePair
end MarkedCancellablePair
namespace MarkedResidualCancellablePair
end MarkedResidualCancellablePair
namespace MarkedBoundaryClosure
end MarkedBoundaryClosure
namespace MarkedBoundaryAtomRotate
end MarkedBoundaryAtomRotate
namespace MarkedBoundaryBlockCommute
end MarkedBoundaryBlockCommute
namespace MarkedCrosscapBlockCommute
end MarkedCrosscapBlockCommute
namespace MarkedHandleBlockCommute
end MarkedHandleBlockCommute
namespace MarkedBoundaryPairContraction
end MarkedBoundaryPairContraction
namespace MarkedBoundaryBlockCommute
end MarkedBoundaryBlockCommute
namespace MarkedCrosscapBlockCommute
end MarkedCrosscapBlockCommute
namespace MarkedHandleBlockCommute
end MarkedHandleBlockCommute
namespace MarkedResidualCancellablePair
end MarkedResidualCancellablePair
namespace ResidualDecomposition
end ResidualDecomposition
namespace ActionablePairReductionResult
end ActionablePairReductionResult
namespace MarkedActionablePairReductionFeature
end MarkedActionablePairReductionFeature
namespace MarkedCancellablePair
end MarkedCancellablePair
namespace MarkedCancellablePair
end MarkedCancellablePair
namespace MarkedBoundaryClosure
end MarkedBoundaryClosure
namespace MarkedBoundaryAtomRotate
end MarkedBoundaryAtomRotate
namespace MarkedBoundaryBlockCommute
end MarkedBoundaryBlockCommute
namespace MarkedCrosscapBlockCommute
end MarkedCrosscapBlockCommute
namespace MarkedHandleBlockCommute
end MarkedHandleBlockCommute
namespace MarkedBoundaryPairContraction
end MarkedBoundaryPairContraction
namespace MarkedResidualPairShortening
end MarkedResidualPairShortening
namespace MarkedResidualCancellablePair
end MarkedResidualCancellablePair
namespace MarkedResidualPairResolution
end MarkedResidualPairResolution
namespace MarkedResidualCancellablePair
end MarkedResidualCancellablePair
namespace MarkedExecutionState
end MarkedExecutionState
namespace MarkedExecutionState
end MarkedExecutionState
namespace TerminalProtectedWord
end TerminalProtectedWord
namespace MarkedExecutionState
end MarkedExecutionState
structure TerminalCompletedWord where
  edgeCount : ℕ
  blocks : List (CompletedBlock edgeCount)
  blocksNonempty : blocks ≠ []
  namesNodup : (CompletedBlock.sequenceNames blocks).Nodup
  valid :
    (Dyck.oneFace
      (CompletedBlock.sequenceWord blocks)).IsSurfaceValid
namespace TerminalCompletedWord
def validPresentation (terminal : TerminalCompletedWord) :
    ValidPresentation :=
  ⟨Dyck.oneFace
      (CompletedBlock.sequenceWord terminal.blocks),
    terminal.valid⟩
def normalForm (terminal : TerminalCompletedWord) :
    NormalForm :=
  CompletedBlock.normalForm terminal.blocks
theorem admissible (terminal : TerminalCompletedWord) :
    terminal.normalForm.IsEvalAdmissible :=
  CompletedBlock.normalForm_isEvalAdmissible_of_ne_nil
    terminal.blocks terminal.blocksNonempty
end TerminalCompletedWord
namespace TerminalProtectedWord
end TerminalProtectedWord
structure TerminalCompletedNormalizer where
  equivalent :
    (terminal : TerminalCompletedWord) →
      NormalizationEquivalent terminal.validPresentation
        (canonicalValidPresentation terminal.normalForm
          terminal.admissible)
namespace TerminalCompletedNormalizer
end TerminalCompletedNormalizer
namespace TerminalProtectedNormalizer
end TerminalProtectedNormalizer
end Pairing
end WordReduction
end FiniteCyclicPresentation
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ClassificationOfSurfaces.FiniteCyclicTerminalNormalization -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
namespace FiniteCyclicPresentation
open SurfaceCellComplex
namespace WordReduction
namespace Pairing
namespace CompletedBlock
@[simp]
theorem sequenceNames_append {n : ℕ}
    (left right : List (CompletedBlock n)) :
    sequenceNames (left ++ right) =
      sequenceNames left ++ sequenceNames right := by
  simp [sequenceNames]
@[simp]
theorem mem_sequenceWord_edge_iff_mem_sequenceNames {n : ℕ}
    (blocks : List (CompletedBlock n)) (edge : Fin n) :
    edge ∈ (sequenceWord blocks).map edgeOfDart ↔
      edge ∈ sequenceNames blocks := by
  induction blocks with
  | nil =>
      simp [sequenceWord,sequenceNames]
  | cons block blocks ih =>
      simp [ih, mem_map_edgeOfDart_word_iff,
        mem_names_iff_mem_edges]
theorem sequenceWord_perm {n : ℕ}
    {left right : List (CompletedBlock n)}
    (hperm : left.Perm right) :
    (sequenceWord left).Perm (sequenceWord right) := by
  simpa [sequenceWord] using
    (hperm.map word).flatten
theorem sequenceNames_perm {n : ℕ}
    {left right : List (CompletedBlock n)}
    (hperm : left.Perm right) :
    (sequenceNames left).Perm (sequenceNames right) := by
  simpa [sequenceNames] using
    (hperm.map names).flatten
theorem sequenceEdgeWord_perm {n : ℕ}
    {left right : List (CompletedBlock n)}
    (hperm : left.Perm right) :
    ((sequenceWord left).map edgeOfDart).Perm
      ((sequenceWord right).map edgeOfDart) :=
  (sequenceWord_perm hperm).map edgeOfDart
theorem sequenceWord_isSurfaceValid_of_perm {n : ℕ}
    {left right : List (CompletedBlock n)}
    (hperm : left.Perm right)
    (valid :
      (Dyck.oneFace (sequenceWord left)).IsSurfaceValid) :
    (Dyck.oneFace (sequenceWord right)).IsSurfaceValid :=
  Dyck.oneFace_isSurfaceValid_of_edgePerm
    (sequenceEdgeWord_perm hperm) valid
end CompletedBlock
namespace TerminalNormalization
def isBoundary {n : ℕ} : CompletedBlock n → Bool
  | .boundary _ _ _ _ => true
  | _ => false
def isCrosscap {n : ℕ} : CompletedBlock n → Bool
  | .crosscap _ _ => true
  | _ => false
def isHandle {n : ℕ} : CompletedBlock n → Bool
  | .handle _ _ => true
  | _ => false
def closedBlocks {n : ℕ}
    (blocks : List (CompletedBlock n)) :
    List (CompletedBlock n) :=
  blocks.filter fun block => !isBoundary block
def boundaryBlocks {n : ℕ}
    (blocks : List (CompletedBlock n)) :
    List (CompletedBlock n) :=
  blocks.filter isBoundary
def boundariesLast {n : ℕ}
    (blocks : List (CompletedBlock n)) :
    List (CompletedBlock n) :=
  closedBlocks blocks ++ boundaryBlocks blocks
def handlesToCrosscaps {n : ℕ} :
    List (CompletedBlock n) → List (CompletedBlock n)
  | [] => []
  | .handle first second :: blocks =>
      .crosscap second false ::
        .crosscap first false ::
          handlesToCrosscaps blocks
  | block :: blocks =>
      block :: handlesToCrosscaps blocks
def orientableTargetNames (p n : ℕ) :
    List (NormalForm.OrientableEdge p n) :=
  (List.ofFn fun i : Fin p =>
      [NormalForm.OrientableEdge.a i,
        NormalForm.OrientableEdge.b i]).flatten ++
    (List.ofFn fun i : Fin n =>
      [NormalForm.OrientableEdge.c i,
        NormalForm.OrientableEdge.h i]).flatten
def nonOrientableTargetNames (p n : ℕ) :
    List (NormalForm.NonOrientableEdge p n) :=
  (List.ofFn fun i : Fin p =>
      [NormalForm.NonOrientableEdge.a i]).flatten ++
    (List.ofFn fun i : Fin n =>
      [NormalForm.NonOrientableEdge.c i,
        NormalForm.NonOrientableEdge.h i]).flatten
theorem orientableTargetNames_nodup (p n : ℕ) :
    (orientableTargetNames p n).Nodup := by
  classical
  unfold orientableTargetNames
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_flatten]
    constructor
    · intro names hnames
      simp only [List.mem_ofFn] at hnames
      rcases hnames with ⟨i, rfl⟩
      simp
    · rw [List.pairwise_ofFn]
      intro i j hij
      simp only [List.Disjoint, List.mem_cons, List.not_mem_nil, or_false, imp_false, not_or,
        forall_eq_or_imp, NormalForm.OrientableEdge.a.injEq, reduceCtorEq, not_false_eq_true,
        and_true, forall_eq, NormalForm.OrientableEdge.b.injEq, true_and, and_self]
      exact Fin.ne_of_lt hij
  · rw [List.nodup_flatten]
    constructor
    · intro names hnames
      simp only [List.mem_ofFn] at hnames
      rcases hnames with ⟨i, rfl⟩
      simp
    · rw [List.pairwise_ofFn]
      intro i j hij
      simp only [List.Disjoint, List.mem_cons, List.not_mem_nil, or_false, imp_false, not_or,
        forall_eq_or_imp, NormalForm.OrientableEdge.c.injEq, reduceCtorEq, not_false_eq_true,
        and_true, forall_eq, NormalForm.OrientableEdge.h.injEq, true_and, and_self]
      exact Fin.ne_of_lt hij
  · intro x hx y hy
    simp only [List.mem_flatten, List.mem_ofFn] at hx hy
    rcases hx with ⟨names, ⟨i, hi⟩, hx⟩
    subst names
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hy with ⟨names, ⟨j, hj⟩, hy⟩
    subst names
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hx with rfl | rfl <;>
      rcases hy with rfl | rfl <;>
      simp
theorem mem_orientableTargetNames (p n : ℕ)
    (edge : NormalForm.OrientableEdge p n) :
    edge ∈ orientableTargetNames p n := by
  cases edge <;>
    simp [orientableTargetNames]
theorem nonOrientableTargetNames_nodup (p n : ℕ) :
    (nonOrientableTargetNames p n).Nodup := by
  classical
  unfold nonOrientableTargetNames
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_flatten]
    constructor
    · intro names hnames
      simp only [List.mem_ofFn] at hnames
      rcases hnames with ⟨i, rfl⟩
      simp
    · rw [List.pairwise_ofFn]
      intro i j hij
      simp only [List.Disjoint, List.mem_cons, List.not_mem_nil, or_false, imp_false, forall_eq,
        NormalForm.NonOrientableEdge.a.injEq]
      exact Fin.ne_of_lt hij
  · rw [List.nodup_flatten]
    constructor
    · intro names hnames
      simp only [List.mem_ofFn] at hnames
      rcases hnames with ⟨i, rfl⟩
      simp
    · rw [List.pairwise_ofFn]
      intro i j hij
      simp only [List.Disjoint, List.mem_cons, List.not_mem_nil, or_false, imp_false, not_or,
        forall_eq_or_imp, NormalForm.NonOrientableEdge.c.injEq, reduceCtorEq, not_false_eq_true,
        and_true, forall_eq, NormalForm.NonOrientableEdge.h.injEq, true_and, and_self]
      exact Fin.ne_of_lt hij
  · intro x hx y hy
    simp only [List.mem_flatten, List.mem_ofFn] at hx hy
    rcases hx with ⟨names, ⟨i, hi⟩, hx⟩
    subst names
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hy with ⟨names, ⟨j, hj⟩, hy⟩
    subst names
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    subst x
    rcases hy with rfl | rfl <;>
      simp
theorem mem_nonOrientableTargetNames (p n : ℕ)
    (edge : NormalForm.NonOrientableEdge p n) :
    edge ∈ nonOrientableTargetNames p n := by
  cases edge <;>
    simp [nonOrientableTargetNames]
@[simp]
theorem orientableTargetNames_length (p n : ℕ) :
    (orientableTargetNames p n).length =
      2 * p + 2 * n := by
  simp [orientableTargetNames, List.sum_ofFn,
    Nat.mul_comm]
@[simp]
theorem nonOrientableTargetNames_length (p n : ℕ) :
    (nonOrientableTargetNames p n).length =
      p + 2 * n := by
  simp [nonOrientableTargetNames, List.sum_ofFn,
    Nat.mul_comm]
theorem boundariesLast_perm {n : ℕ}
    (blocks : List (CompletedBlock n)) :
    (boundariesLast blocks).Perm blocks := by
  unfold boundariesLast closedBlocks boundaryBlocks
  simpa only [Bool.not_not] using
    (List.filter_append_perm
      (fun block : CompletedBlock n => !isBoundary block)
      blocks)
theorem boundariesLastInContext_perm {n : ℕ}
    (before blocks after : List (CompletedBlock n)) :
    (before ++ boundariesLast blocks ++ after).Perm
      (before ++ blocks ++ after) := by
  simpa [List.append_assoc] using
    (List.Perm.append_right after
      (List.Perm.append_left before
        (boundariesLast_perm blocks)))
theorem crosscapCount_eq_countP {n : ℕ}
    (blocks : List (CompletedBlock n)) :
    CompletedBlock.crosscapCount blocks =
      blocks.countP isCrosscap := by
  induction blocks with
  | nil =>
      rfl
  | cons block blocks ih =>
      cases block <;>
        simp [CompletedBlock.crosscapCount,
          List.countP_cons, isCrosscap, ih] <;> omega
theorem handleCount_eq_countP {n : ℕ}
    (blocks : List (CompletedBlock n)) :
    CompletedBlock.handleCount blocks =
      blocks.countP isHandle := by
  induction blocks with
  | nil =>
      rfl
  | cons block blocks ih =>
      cases block <;>
        simp [CompletedBlock.handleCount,
          List.countP_cons, isHandle, ih] <;> omega
theorem boundaryCount_eq_countP {n : ℕ}
    (blocks : List (CompletedBlock n)) :
    CompletedBlock.boundaryCount blocks =
      blocks.countP isBoundary := by
  induction blocks with
  | nil =>
      rfl
  | cons block blocks ih =>
      cases block <;>
        simp [CompletedBlock.boundaryCount,
          List.countP_cons, isBoundary, ih] <;> omega
theorem sequenceNames_length {n : ℕ}
    (blocks : List (CompletedBlock n)) :
    (CompletedBlock.sequenceNames blocks).length =
      CompletedBlock.crosscapCount blocks +
        2 * CompletedBlock.handleCount blocks +
        2 * CompletedBlock.boundaryCount blocks := by
  induction blocks with
  | nil =>
      rfl
  | cons block blocks ih =>
      cases block <;>
        simp [CompletedBlock.sequenceNames,
          CompletedBlock.names,
          CompletedBlock.crosscapCount,
          CompletedBlock.handleCount,
          CompletedBlock.boundaryCount] at ih ⊢ <;>
        omega
theorem counts_eq_of_perm {n : ℕ}
    {left right : List (CompletedBlock n)}
    (hperm : left.Perm right) :
    CompletedBlock.crosscapCount left =
        CompletedBlock.crosscapCount right ∧
      CompletedBlock.handleCount left =
        CompletedBlock.handleCount right ∧
      CompletedBlock.boundaryCount left =
        CompletedBlock.boundaryCount right := by
  refine ⟨?_, ?_, ?_⟩
  · rw [crosscapCount_eq_countP,
      crosscapCount_eq_countP]
    exact hperm.countP_eq isCrosscap
  · rw [handleCount_eq_countP,
      handleCount_eq_countP]
    exact hperm.countP_eq isHandle
  · rw [boundaryCount_eq_countP,
      boundaryCount_eq_countP]
    exact hperm.countP_eq isBoundary
theorem normalForm_eq_of_perm {n : ℕ}
    {left right : List (CompletedBlock n)}
    (hperm : left.Perm right) :
    CompletedBlock.normalForm left =
      CompletedBlock.normalForm right := by
  rcases counts_eq_of_perm hperm with
    ⟨hcrosscap, hhandle, hboundary⟩
  simp only [CompletedBlock.normalForm]
  rw [hcrosscap, hhandle, hboundary]
theorem TerminalCompletedWord.allNamesMem
    (terminal : TerminalCompletedWord)
    (edge : Fin terminal.edgeCount) :
    edge ∈
      CompletedBlock.sequenceNames terminal.blocks := by
  have hmultiplicity :=
    terminal.valid.2.2.2 edge
  rw [Dyck.oneFace_edgeMultiplicity] at hmultiplicity
  apply
    (CompletedBlock.mem_sequenceWord_edge_iff_mem_sequenceNames
      terminal.blocks edge).mp
  apply List.count_pos_iff.mp
  rcases hmultiplicity with h | h <;> omega
noncomputable def edgeEquivOfNameLists
    {Source Target : Type*}
    [DecidableEq Source] [DecidableEq Target]
    (sourceNames : List Source)
    (targetNames : List Target)
    (sourceNodup : sourceNames.Nodup)
    (sourceAll : ∀ source : Source, source ∈ sourceNames)
    (targetNodup : targetNames.Nodup)
    (targetAll : ∀ target : Target, target ∈ targetNames)
    (length_eq : sourceNames.length = targetNames.length) :
    Source ≃ Target :=
  (sourceNodup.getEquivOfForallMemList
      sourceNames sourceAll).symm |>.trans
    ((finCongr length_eq).trans
      (targetNodup.getEquivOfForallMemList
        targetNames targetAll))
theorem map_edgeEquivOfNameLists
    {Source Target : Type*}
    [DecidableEq Source] [DecidableEq Target]
    (sourceNames : List Source)
    (targetNames : List Target)
    (sourceNodup : sourceNames.Nodup)
    (sourceAll : ∀ source : Source, source ∈ sourceNames)
    (targetNodup : targetNames.Nodup)
    (targetAll : ∀ target : Target, target ∈ targetNames)
    (length_eq : sourceNames.length = targetNames.length) :
    sourceNames.map
        (edgeEquivOfNameLists sourceNames targetNames
          sourceNodup sourceAll targetNodup targetAll
          length_eq) =
      targetNames := by
  apply List.ext_get
  · simpa using length_eq
  · intro index hsource htarget
    have hsource' :
        index < sourceNames.length := by
      simpa using hsource
    have hindex :
        sourceNames.idxOf sourceNames[index] = index := by
      simpa using
        List.get_idxOf sourceNodup
          (⟨index, hsource'⟩ :
            Fin sourceNames.length)
    simp only [List.get_eq_getElem,
      List.getElem_map]
    simp [edgeEquivOfNameLists, hindex]
inductive BlockKind
  | crosscap
  | handle
  | boundary
  deriving DecidableEq, Repr
def blockKind {n : ℕ} : CompletedBlock n → BlockKind
  | .crosscap _ _ => .crosscap
  | .handle _ _ => .handle
  | .boundary _ _ _ _ => .boundary
def blockKinds {n : ℕ}
    (blocks : List (CompletedBlock n)) :
    List BlockKind :=
  blocks.map blockKind
def reverseForBlocks {n : ℕ} :
    List (CompletedBlock n) → Fin n → Bool
  | [], _ => false
  | .crosscap anchor negative :: blocks, edge =>
      if edge = anchor then negative
      else reverseForBlocks blocks edge
  | .handle first second :: blocks, edge =>
      if edge = first then false
      else if edge = second then false
      else reverseForBlocks blocks edge
  | .boundary carrier hole
        carrierNegative holeNegative :: blocks, edge =>
      if edge = carrier then carrierNegative
      else if edge = hole then holeNegative
      else reverseForBlocks blocks edge
def normalizedBlockWord {n : ℕ} {Edge : Type*}
    (edgeEquiv : Fin n ≃ Edge) :
    CompletedBlock n → List (SignedDart Edge)
  | .crosscap anchor _ =>
      [.pos (edgeEquiv anchor),
        .pos (edgeEquiv anchor)]
  | .handle first second =>
      [.pos (edgeEquiv first),
        .pos (edgeEquiv second),
        .neg (edgeEquiv first),
        .neg (edgeEquiv second)]
  | .boundary carrier hole _ _ =>
      [.pos (edgeEquiv carrier),
        .pos (edgeEquiv hole),
        .neg (edgeEquiv carrier)]
def normalizedSequenceWord {n : ℕ} {Edge : Type*}
    (edgeEquiv : Fin n ≃ Edge) :
    List (CompletedBlock n) → List (SignedDart Edge)
  | [] => []
  | block :: blocks =>
      normalizedBlockWord edgeEquiv block ++
        normalizedSequenceWord edgeEquiv blocks
def wordFromKinds {Edge : Type*} :
    List BlockKind → List Edge → List (SignedDart Edge)
  | [], _ => []
  | .crosscap :: kinds, edge :: names =>
      [.pos edge, .pos edge] ++ wordFromKinds kinds names
  | .handle :: kinds, first :: second :: names =>
      [.pos first, .pos second, .neg first, .neg second] ++
        wordFromKinds kinds names
  | .boundary :: kinds, carrier :: hole :: names =>
      [.pos carrier, .pos hole, .neg carrier] ++
        wordFromKinds kinds names
  | _, _ => []
theorem normalizedSequenceWord_eq_wordFromKinds
    {n : ℕ} {Edge : Type*}
    (edgeEquiv : Fin n ≃ Edge)
    (blocks : List (CompletedBlock n)) :
    normalizedSequenceWord edgeEquiv blocks =
      wordFromKinds (blockKinds blocks)
        ((CompletedBlock.sequenceNames blocks).map edgeEquiv) := by
  induction blocks with
  | nil =>
      rfl
  | cons block blocks ih =>
      cases block <;>
        simp [normalizedSequenceWord, normalizedBlockWord,
          blockKinds, blockKind, CompletedBlock.sequenceNames,
          CompletedBlock.names, wordFromKinds, ih]
theorem blockKinds_boundaryBlocks {n : ℕ}
    (blocks : List (CompletedBlock n)) :
    blockKinds (boundaryBlocks blocks) =
      List.replicate (CompletedBlock.boundaryCount blocks)
        BlockKind.boundary := by
  induction blocks with
  | nil =>
      rfl
  | cons block blocks ih =>
      cases block with
      | crosscap anchor negative =>
          simpa [boundaryBlocks, blockKinds, isBoundary,
            CompletedBlock.boundaryCount] using ih
      | handle first second =>
          simpa [boundaryBlocks, blockKinds, isBoundary,
            CompletedBlock.boundaryCount] using ih
      | boundary carrier hole carrierNegative holeNegative =>
          change
            BlockKind.boundary ::
                blockKinds (boundaryBlocks blocks) =
              List.replicate
                (1 + CompletedBlock.boundaryCount blocks)
                BlockKind.boundary
          rw [show
            1 + CompletedBlock.boundaryCount blocks =
              (CompletedBlock.boundaryCount blocks).succ by omega,
            List.replicate_succ]
          exact congrArg (List.cons BlockKind.boundary) ih
theorem blockKinds_closedBlocks_of_crosscapCount_eq_zero {n : ℕ}
    (blocks : List (CompletedBlock n))
    (hzero : CompletedBlock.crosscapCount blocks = 0) :
    blockKinds (closedBlocks blocks) =
      List.replicate (CompletedBlock.handleCount blocks)
        BlockKind.handle := by
  induction blocks with
  | nil =>
      rfl
  | cons block blocks ih =>
      cases block with
      | crosscap anchor negative =>
          simp [CompletedBlock.crosscapCount] at hzero
      | handle first second =>
          simp only [CompletedBlock.crosscapCount] at hzero
          change
            BlockKind.handle ::
                blockKinds (closedBlocks blocks) =
              List.replicate
                (1 + CompletedBlock.handleCount blocks)
                BlockKind.handle
          rw [show
            1 + CompletedBlock.handleCount blocks =
              (CompletedBlock.handleCount blocks).succ by omega,
            List.replicate_succ]
          exact
            congrArg (List.cons BlockKind.handle)
              (ih hzero)
      | boundary carrier hole carrierNegative holeNegative =>
          simp only [CompletedBlock.crosscapCount] at hzero
          simpa [closedBlocks, blockKinds, isBoundary,
            CompletedBlock.handleCount] using ih hzero
theorem blockKinds_closedBlocks_of_handleCount_eq_zero {n : ℕ}
    (blocks : List (CompletedBlock n))
    (hzero : CompletedBlock.handleCount blocks = 0) :
    blockKinds (closedBlocks blocks) =
      List.replicate (CompletedBlock.crosscapCount blocks)
        BlockKind.crosscap := by
  induction blocks with
  | nil =>
      rfl
  | cons block blocks ih =>
      cases block with
      | crosscap anchor negative =>
          simp only [CompletedBlock.handleCount] at hzero
          change
            BlockKind.crosscap ::
                blockKinds (closedBlocks blocks) =
              List.replicate
                (1 + CompletedBlock.crosscapCount blocks)
                BlockKind.crosscap
          rw [show
            1 + CompletedBlock.crosscapCount blocks =
              (CompletedBlock.crosscapCount blocks).succ by omega,
            List.replicate_succ]
          exact
            congrArg (List.cons BlockKind.crosscap)
              (ih hzero)
      | handle first second =>
          simp [CompletedBlock.handleCount] at hzero
      | boundary carrier hole carrierNegative holeNegative =>
          simp only [CompletedBlock.handleCount] at hzero
          simpa [closedBlocks, blockKinds, isBoundary,
            CompletedBlock.crosscapCount] using ih hzero
theorem blockKinds_boundariesLast_of_crosscapCount_eq_zero
    {n : ℕ}
    (blocks : List (CompletedBlock n))
    (hzero : CompletedBlock.crosscapCount blocks = 0) :
    blockKinds (boundariesLast blocks) =
      List.replicate (CompletedBlock.handleCount blocks)
          BlockKind.handle ++
        List.replicate (CompletedBlock.boundaryCount blocks)
          BlockKind.boundary := by
  rw [boundariesLast]
  simp only [blockKinds, List.map_append]
  rw [show
      (closedBlocks blocks).map blockKind =
        List.replicate (CompletedBlock.handleCount blocks)
          BlockKind.handle by
      simpa only [blockKinds] using
        blockKinds_closedBlocks_of_crosscapCount_eq_zero
          blocks hzero,
    show
      (boundaryBlocks blocks).map blockKind =
        List.replicate (CompletedBlock.boundaryCount blocks)
          BlockKind.boundary by
      simpa only [blockKinds] using
        blockKinds_boundaryBlocks blocks]
theorem blockKinds_boundariesLast_of_handleCount_eq_zero
    {n : ℕ}
    (blocks : List (CompletedBlock n))
    (hzero : CompletedBlock.handleCount blocks = 0) :
    blockKinds (boundariesLast blocks) =
      List.replicate (CompletedBlock.crosscapCount blocks)
          BlockKind.crosscap ++
        List.replicate (CompletedBlock.boundaryCount blocks)
          BlockKind.boundary := by
  rw [boundariesLast]
  simp only [blockKinds, List.map_append]
  rw [show
      (closedBlocks blocks).map blockKind =
        List.replicate (CompletedBlock.crosscapCount blocks)
          BlockKind.crosscap by
      simpa only [blockKinds] using
        blockKinds_closedBlocks_of_handleCount_eq_zero
          blocks hzero,
    show
      (boundaryBlocks blocks).map blockKind =
        List.replicate (CompletedBlock.boundaryCount blocks)
          BlockKind.boundary by
      simpa only [blockKinds] using
        blockKinds_boundaryBlocks blocks]
theorem wordFromKinds_handles_append
    {Index Edge : Type*}
    (indices : List Index)
    (first second : Index → Edge)
    (kinds : List BlockKind)
    (names : List Edge) :
    wordFromKinds
        (List.replicate indices.length BlockKind.handle ++
          kinds)
        ((indices.map fun i => [first i, second i]).flatten ++
          names) =
      (indices.map fun i =>
        [.pos (first i), .pos (second i),
          .neg (first i), .neg (second i)]).flatten ++
        wordFromKinds kinds names := by
  induction indices with
  | nil =>
      rfl
  | cons index indices ih =>
      simp only [List.length_cons, List.replicate_succ,
        List.cons_append, List.map_cons, List.flatten_cons]
      simp [wordFromKinds, ih]
theorem wordFromKinds_crosscaps_append
    {Index Edge : Type*}
    (indices : List Index)
    (edge : Index → Edge)
    (kinds : List BlockKind)
    (names : List Edge) :
    wordFromKinds
        (List.replicate indices.length BlockKind.crosscap ++
          kinds)
        ((indices.map fun i => [edge i]).flatten ++ names) =
      (indices.map fun i =>
        [.pos (edge i), .pos (edge i)]).flatten ++
        wordFromKinds kinds names := by
  induction indices with
  | nil =>
      rfl
  | cons index indices ih =>
      simp only [List.length_cons, List.replicate_succ,
        List.cons_append, List.map_cons, List.flatten_cons]
      simp [wordFromKinds, ih]
theorem wordFromKinds_boundaries
    {Index Edge : Type*}
    (indices : List Index)
    (carrier hole : Index → Edge) :
    wordFromKinds
        (List.replicate indices.length BlockKind.boundary)
        (indices.map fun i => [carrier i, hole i]).flatten =
      (indices.map fun i =>
        [.pos (carrier i), .pos (hole i),
          .neg (carrier i)]).flatten := by
  induction indices with
  | nil =>
      rfl
  | cons index indices ih =>
      simp only [List.length_cons, List.replicate_succ,
        List.map_cons, List.flatten_cons]
      simp [wordFromKinds, ih]
theorem wordFromKinds_orientableTarget
    (p n : ℕ) :
    wordFromKinds
        (List.replicate p BlockKind.handle ++
          List.replicate n BlockKind.boundary)
        (orientableTargetNames p n) =
      NormalForm.orientableBoundaryWord p n := by
  let pIndices := List.ofFn (fun i : Fin p => i)
  let nIndices := List.ofFn (fun i : Fin n => i)
  calc
    _ =
        (pIndices.map fun i =>
          [.pos (NormalForm.OrientableEdge.a i),
            .pos (NormalForm.OrientableEdge.b i),
            .neg (NormalForm.OrientableEdge.a i),
            .neg (NormalForm.OrientableEdge.b i)]).flatten ++
          wordFromKinds
            (List.replicate n BlockKind.boundary)
            (nIndices.map fun i =>
              [NormalForm.OrientableEdge.c i,
                NormalForm.OrientableEdge.h i]).flatten := by
      simpa [orientableTargetNames, pIndices, nIndices,
        List.map_ofFn, Function.comp_def] using
        wordFromKinds_handles_append
          pIndices
          (fun i => NormalForm.OrientableEdge.a i)
          (fun i => NormalForm.OrientableEdge.b i)
          (List.replicate n BlockKind.boundary)
          ((nIndices.map fun i =>
            [NormalForm.OrientableEdge.c i,
              NormalForm.OrientableEdge.h i]).flatten)
    _ =
        (pIndices.map fun i =>
          [.pos (NormalForm.OrientableEdge.a i),
            .pos (NormalForm.OrientableEdge.b i),
            .neg (NormalForm.OrientableEdge.a i),
            .neg (NormalForm.OrientableEdge.b i)]).flatten ++
          (nIndices.map fun i =>
            [.pos (NormalForm.OrientableEdge.c i),
              .pos (NormalForm.OrientableEdge.h i),
              .neg (NormalForm.OrientableEdge.c i)]).flatten := by
      simpa [nIndices] using
        congrArg
          (fun tail =>
            (pIndices.map fun i =>
              [.pos (NormalForm.OrientableEdge.a i),
                .pos (NormalForm.OrientableEdge.b i),
                .neg (NormalForm.OrientableEdge.a i),
                .neg (NormalForm.OrientableEdge.b i)]).flatten ++
              tail)
          (wordFromKinds_boundaries
            nIndices
            (fun i => NormalForm.OrientableEdge.c i)
            (fun i => NormalForm.OrientableEdge.h i))
    _ = NormalForm.orientableBoundaryWord p n := by
      simp [NormalForm.orientableBoundaryWord,
        NormalForm.orientableHandleBlock,
        NormalForm.orientableBoundaryBlock,
        pIndices, nIndices, List.map_ofFn,
        Function.comp_def]
theorem wordFromKinds_nonOrientableTarget
    (p n : ℕ) :
    wordFromKinds
        (List.replicate p BlockKind.crosscap ++
          List.replicate n BlockKind.boundary)
        (nonOrientableTargetNames p n) =
      NormalForm.nonOrientableBoundaryWord p n := by
  let pIndices := List.ofFn (fun i : Fin p => i)
  let nIndices := List.ofFn (fun i : Fin n => i)
  calc
    _ =
        (pIndices.map fun i =>
          [.pos (NormalForm.NonOrientableEdge.a i),
            .pos (NormalForm.NonOrientableEdge.a i)]).flatten ++
          wordFromKinds
            (List.replicate n BlockKind.boundary)
            (nIndices.map fun i =>
              [NormalForm.NonOrientableEdge.c i,
                NormalForm.NonOrientableEdge.h i]).flatten := by
      simpa [nonOrientableTargetNames, pIndices, nIndices,
        List.map_ofFn, Function.comp_def] using
        wordFromKinds_crosscaps_append
          pIndices
          (fun i => NormalForm.NonOrientableEdge.a i)
          (List.replicate n BlockKind.boundary)
          ((nIndices.map fun i =>
            [NormalForm.NonOrientableEdge.c i,
              NormalForm.NonOrientableEdge.h i]).flatten)
    _ =
        (pIndices.map fun i =>
          [.pos (NormalForm.NonOrientableEdge.a i),
            .pos (NormalForm.NonOrientableEdge.a i)]).flatten ++
          (nIndices.map fun i =>
            [.pos (NormalForm.NonOrientableEdge.c i),
              .pos (NormalForm.NonOrientableEdge.h i),
              .neg (NormalForm.NonOrientableEdge.c i)]).flatten := by
      simpa [nIndices] using
        congrArg
          (fun tail =>
            (pIndices.map fun i =>
              [.pos (NormalForm.NonOrientableEdge.a i),
                .pos (NormalForm.NonOrientableEdge.a i)]).flatten ++
              tail)
          (wordFromKinds_boundaries
            nIndices
            (fun i => NormalForm.NonOrientableEdge.c i)
            (fun i => NormalForm.NonOrientableEdge.h i))
    _ = NormalForm.nonOrientableBoundaryWord p n := by
      simp [NormalForm.nonOrientableBoundaryWord,
        NormalForm.nonOrientableCrosscapBlock,
        NormalForm.nonOrientableBoundaryBlock,
        pIndices, nIndices, List.map_ofFn,
        Function.comp_def]
theorem reverseForBlocks_cons_of_mem_tail {n : ℕ}
    (block : CompletedBlock n)
    (blocks : List (CompletedBlock n))
    (edge : Fin n)
    (hdisjoint :
      ∀ head ∈ block.names,
        ∀ tail ∈ CompletedBlock.sequenceNames blocks,
          head ≠ tail)
    (hedge :
      edge ∈ CompletedBlock.sequenceNames blocks) :
    reverseForBlocks (block :: blocks) edge =
      reverseForBlocks blocks edge := by
  cases block with
  | crosscap anchor negative =>
      have hne : edge ≠ anchor := by
        intro h
        subst edge
        exact hdisjoint anchor
          (by simp [CompletedBlock.names])
          anchor hedge rfl
      simp [reverseForBlocks, hne]
  | handle first second =>
      have hfirst : edge ≠ first := by
        intro h
        subst edge
        exact hdisjoint first
          (by simp [CompletedBlock.names])
          first hedge rfl
      have hsecond : edge ≠ second := by
        intro h
        subst edge
        exact hdisjoint second
          (by simp [CompletedBlock.names])
          second hedge rfl
      simp [reverseForBlocks, hfirst, hsecond]
  | boundary carrier hole
      carrierNegative holeNegative =>
      have hcarrier : edge ≠ carrier := by
        intro h
        subst edge
        exact hdisjoint carrier
          (by simp [CompletedBlock.names])
          carrier hedge rfl
      have hhole : edge ≠ hole := by
        intro h
        subst edge
        exact hdisjoint hole
          (by simp [CompletedBlock.names])
          hole hedge rfl
      simp [reverseForBlocks, hcarrier, hhole]
theorem map_sequenceWord_signedRelabeling_normalized
    {n : ℕ} {Edge : Type*}
    (edgeEquiv : Fin n ≃ Edge)
    (blocks : List (CompletedBlock n))
    (hnames :
      (CompletedBlock.sequenceNames blocks).Nodup) :
    (CompletedBlock.sequenceWord blocks).map
        (signedRelabeling edgeEquiv
          (reverseForBlocks blocks)).mapDart =
      normalizedSequenceWord edgeEquiv blocks := by
  induction blocks with
  | nil =>
      rfl
  | cons block blocks ih =>
      rw [CompletedBlock.sequenceNames_cons,
        List.nodup_append] at hnames
      rcases hnames with
        ⟨hblockNodup, htailNodup, hdisjoint⟩
      have htailMap :
          (CompletedBlock.sequenceWord blocks).map
              (signedRelabeling edgeEquiv
                (reverseForBlocks (block :: blocks))).mapDart =
            (CompletedBlock.sequenceWord blocks).map
              (signedRelabeling edgeEquiv
                (reverseForBlocks blocks)).mapDart := by
        apply List.map_congr_left
        intro dart hdart
        have hedge :
            edgeOfDart dart ∈
              CompletedBlock.sequenceNames blocks := by
          apply
            (CompletedBlock.mem_sequenceWord_edge_iff_mem_sequenceNames
              blocks (edgeOfDart dart)).mp
          exact List.mem_map.mpr ⟨dart, hdart, rfl⟩
        have hreverse :=
          reverseForBlocks_cons_of_mem_tail
            block blocks (edgeOfDart dart)
            hdisjoint hedge
        cases dart with
        | pos edge =>
            have hreverse' :
                reverseForBlocks (block :: blocks) edge =
                  reverseForBlocks blocks edge := by
              simpa only [edgeOfDart] using hreverse
            simp [signedRelabeling,
              EdgeRelabeling.mapDart, hreverse'] <;> rfl
        | neg edge =>
            have hreverse' :
                reverseForBlocks (block :: blocks) edge =
                  reverseForBlocks blocks edge := by
              simpa only [edgeOfDart] using hreverse
            simp [signedRelabeling,
              EdgeRelabeling.mapDart, hreverse'] <;> rfl
      have hheadMap :
          block.word.map
              (signedRelabeling edgeEquiv
                (reverseForBlocks (block :: blocks))).mapDart =
            normalizedBlockWord edgeEquiv block := by
        cases block with
        | crosscap anchor negative =>
            apply
              ExtractedBlock.map_word_crosscap_normalized
                edgeEquiv
                  (reverseForBlocks
                    (CompletedBlock.crosscap anchor negative ::
                      blocks))
                  anchor negative
            simp [reverseForBlocks]
        | handle first second =>
            apply
              ExtractedBlock.map_word_handle_normalized
                edgeEquiv
                  (reverseForBlocks
                    (CompletedBlock.handle first second ::
                      blocks))
                  first second
            · simp [reverseForBlocks]
            · simp [reverseForBlocks]
        | boundary carrier hole
            carrierNegative holeNegative =>
            have hcarrierHole : carrier ≠ hole := by
              simpa [CompletedBlock.names] using hblockNodup
            apply map_boundaryLoopWord_normalized
              edgeEquiv
                (reverseForBlocks
                  (CompletedBlock.boundary carrier hole
                    carrierNegative holeNegative ::
                    blocks))
                carrier hole carrierNegative holeNegative
            · simp [reverseForBlocks]
            · simp [reverseForBlocks,
                hcarrierHole.symm]
      rw [CompletedBlock.sequenceWord_cons,
        List.map_append, hheadMap, htailMap,
        ih htailNodup]
      rfl
noncomputable def orientableOrderedResult
    (terminal : TerminalCompletedWord)
    (hcrosscap :
      CompletedBlock.crosscapCount terminal.blocks = 0)
    (hshape :
      blockKinds terminal.blocks =
        List.replicate
            (CompletedBlock.handleCount terminal.blocks)
            BlockKind.handle ++
          List.replicate
            (CompletedBlock.boundaryCount terminal.blocks)
            BlockKind.boundary) :
    NormalizationResult terminal.validPresentation := by
  let p := CompletedBlock.handleCount terminal.blocks
  let n := CompletedBlock.boundaryCount terminal.blocks
  have hlength :
      (CompletedBlock.sequenceNames terminal.blocks).length =
        (orientableTargetNames p n).length := by
    rw [sequenceNames_length,
      orientableTargetNames_length]
    simp only [p, n]
    omega
  let edgeEquiv :
      Fin terminal.edgeCount ≃
        NormalForm.OrientableEdge p n :=
    edgeEquivOfNameLists
      (CompletedBlock.sequenceNames terminal.blocks)
      (orientableTargetNames p n)
      terminal.namesNodup
      (TerminalNormalization.TerminalCompletedWord.allNamesMem
        terminal)
      (orientableTargetNames_nodup p n)
      (mem_orientableTargetNames p n)
      hlength
  have hnamesMap :
      (CompletedBlock.sequenceNames terminal.blocks).map
          edgeEquiv =
        orientableTargetNames p n := by
    exact
      map_edgeEquivOfNameLists
        (CompletedBlock.sequenceNames terminal.blocks)
        (orientableTargetNames p n)
        terminal.namesNodup
        (TerminalNormalization.TerminalCompletedWord.allNamesMem
          terminal)
        (orientableTargetNames_nodup p n)
        (mem_orientableTargetNames p n)
        hlength
  have hmapped :
      (CompletedBlock.sequenceWord terminal.blocks).map
          (signedRelabeling edgeEquiv
            (reverseForBlocks terminal.blocks)).mapDart =
        NormalForm.orientableBoundaryWord p n := by
    rw [map_sequenceWord_signedRelabeling_normalized
      edgeEquiv terminal.blocks terminal.namesNodup]
    rw [normalizedSequenceWord_eq_wordFromKinds]
    rw [hshape]
    simp only [p, n] at hnamesMap ⊢
    rw [hnamesMap, wordFromKinds_orientableTarget]
  have hrotated :
      ((CompletedBlock.sequenceWord terminal.blocks).map
          (signedRelabeling edgeEquiv
            (reverseForBlocks terminal.blocks)).mapDart).IsRotated
        (NormalForm.orientableBoundaryWord p n) := by
    rw [hmapped]
  have hnormalForm :
      terminal.normalForm =
        NormalForm.orientable p n := by
    simp [TerminalCompletedWord.normalForm,
      CompletedBlock.normalForm, p, n, hcrosscap]
  have hadmissible :
      (NormalForm.orientable p n).IsEvalAdmissible := by
    rw [← hnormalForm]
    exact terminal.admissible
  let result :=
    orientableNormalizationResultOfSignedRotated
      (CompletedBlock.sequenceWord terminal.blocks)
      (signedRelabeling edgeEquiv
        (reverseForBlocks terminal.blocks))
      hrotated terminal.valid hadmissible
  have hresultNormalForm :
      result.normalForm =
        NormalForm.orientable p n :=
    rfl
  have htarget :
      canonicalValidPresentation result.normalForm
          result.admissible =
        canonicalValidPresentation terminal.normalForm
          terminal.admissible := by
    apply ValidPresentation.ext
    simp only [canonicalValidPresentation_presentation]
    exact congrArg NormalForm.canonicalPresentation
      (hresultNormalForm.trans hnormalForm.symm)
  exact
    { normalForm := terminal.normalForm
      admissible := terminal.admissible
      equivalent := by
        rw [← htarget]
        exact result.equivalent }
noncomputable def nonOrientableOrderedResult
    (terminal : TerminalCompletedWord)
    (hhandle :
      CompletedBlock.handleCount terminal.blocks = 0)
    (hcrosscap :
      CompletedBlock.crosscapCount terminal.blocks ≠ 0)
    (hshape :
      blockKinds terminal.blocks =
        List.replicate
            (CompletedBlock.crosscapCount terminal.blocks)
            BlockKind.crosscap ++
          List.replicate
            (CompletedBlock.boundaryCount terminal.blocks)
            BlockKind.boundary) :
    NormalizationResult terminal.validPresentation := by
  let p := CompletedBlock.crosscapCount terminal.blocks
  let n := CompletedBlock.boundaryCount terminal.blocks
  have hlength :
      (CompletedBlock.sequenceNames terminal.blocks).length =
        (nonOrientableTargetNames p n).length := by
    rw [sequenceNames_length,
      nonOrientableTargetNames_length]
    simp only [p, n]
    omega
  let edgeEquiv :
      Fin terminal.edgeCount ≃
        NormalForm.NonOrientableEdge p n :=
    edgeEquivOfNameLists
      (CompletedBlock.sequenceNames terminal.blocks)
      (nonOrientableTargetNames p n)
      terminal.namesNodup
      (TerminalNormalization.TerminalCompletedWord.allNamesMem
        terminal)
      (nonOrientableTargetNames_nodup p n)
      (mem_nonOrientableTargetNames p n)
      hlength
  have hnamesMap :
      (CompletedBlock.sequenceNames terminal.blocks).map
          edgeEquiv =
        nonOrientableTargetNames p n := by
    exact
      map_edgeEquivOfNameLists
        (CompletedBlock.sequenceNames terminal.blocks)
        (nonOrientableTargetNames p n)
        terminal.namesNodup
        (TerminalNormalization.TerminalCompletedWord.allNamesMem
          terminal)
        (nonOrientableTargetNames_nodup p n)
        (mem_nonOrientableTargetNames p n)
        hlength
  have hmapped :
      (CompletedBlock.sequenceWord terminal.blocks).map
          (signedRelabeling edgeEquiv
            (reverseForBlocks terminal.blocks)).mapDart =
        NormalForm.nonOrientableBoundaryWord p n := by
    rw [map_sequenceWord_signedRelabeling_normalized
      edgeEquiv terminal.blocks terminal.namesNodup]
    rw [normalizedSequenceWord_eq_wordFromKinds]
    rw [hshape]
    simp only [p, n] at hnamesMap ⊢
    rw [hnamesMap, wordFromKinds_nonOrientableTarget]
  have hrotated :
      ((CompletedBlock.sequenceWord terminal.blocks).map
          (signedRelabeling edgeEquiv
            (reverseForBlocks terminal.blocks)).mapDart).IsRotated
        (NormalForm.nonOrientableBoundaryWord p n) := by
    rw [hmapped]
  have hnormalForm :
      terminal.normalForm =
        NormalForm.nonOrientable p n := by
    simp [TerminalCompletedWord.normalForm,
      CompletedBlock.normalForm, p, n,
      hhandle, hcrosscap]
  have hadmissible :
      (NormalForm.nonOrientable p n).IsEvalAdmissible := by
    rw [← hnormalForm]
    exact terminal.admissible
  let result :=
    nonOrientableNormalizationResultOfSignedRotated
      (CompletedBlock.sequenceWord terminal.blocks)
      (signedRelabeling edgeEquiv
        (reverseForBlocks terminal.blocks))
      hrotated terminal.valid hadmissible
  have hresultNormalForm :
      result.normalForm =
        NormalForm.nonOrientable p n :=
    rfl
  have htarget :
      canonicalValidPresentation result.normalForm
          result.admissible =
        canonicalValidPresentation terminal.normalForm
          terminal.admissible := by
    apply ValidPresentation.ext
    simp only [canonicalValidPresentation_presentation]
    exact congrArg NormalForm.canonicalPresentation
      (hresultNormalForm.trans hnormalForm.symm)
  exact
    { normalForm := terminal.normalForm
      admissible := terminal.admissible
      equivalent := by
        rw [← htarget]
        exact result.equivalent }
theorem handlesToCrosscaps_sequenceNames_perm {n : ℕ}
    (blocks : List (CompletedBlock n)) :
    (CompletedBlock.sequenceNames
      (handlesToCrosscaps blocks)).Perm
      (CompletedBlock.sequenceNames blocks) := by
  induction blocks with
  | nil =>
      exact List.Perm.refl _
  | cons block blocks ih =>
      cases block with
      | crosscap carrier negative =>
          simpa [handlesToCrosscaps,
            CompletedBlock.names] using ih.cons carrier
      | boundary carrier hole
          carrierNegative holeNegative =>
          simpa [handlesToCrosscaps,
            CompletedBlock.names] using
            (ih.cons hole |>.cons carrier)
      | handle first second =>
          simp only [handlesToCrosscaps,
            CompletedBlock.sequenceNames_cons,
            CompletedBlock.names]
          exact
            (List.Perm.swap first second
              (CompletedBlock.sequenceNames
                (handlesToCrosscaps blocks))).trans
              (ih.cons second |>.cons first)
theorem handleCount_handlesToCrosscaps_eq_zero {n : ℕ}
    (blocks : List (CompletedBlock n)) :
    CompletedBlock.handleCount
      (handlesToCrosscaps blocks) = 0 := by
  induction blocks with
  | nil =>
      rfl
  | cons block blocks ih =>
      cases block <;>
        simp [handlesToCrosscaps,
          CompletedBlock.handleCount, ih]
theorem crosscapCount_handlesToCrosscaps {n : ℕ}
    (blocks : List (CompletedBlock n)) :
    CompletedBlock.crosscapCount
        (handlesToCrosscaps blocks) =
      CompletedBlock.crosscapCount blocks +
        2 * CompletedBlock.handleCount blocks := by
  induction blocks with
  | nil =>
      rfl
  | cons block blocks ih =>
      cases block <;>
        simp [handlesToCrosscaps,
          CompletedBlock.crosscapCount,
          CompletedBlock.handleCount, ih] <;>
        omega
theorem boundaryCount_handlesToCrosscaps {n : ℕ}
    (blocks : List (CompletedBlock n)) :
    CompletedBlock.boundaryCount
        (handlesToCrosscaps blocks) =
      CompletedBlock.boundaryCount blocks := by
  induction blocks with
  | nil =>
      rfl
  | cons block blocks ih =>
      cases block <;>
        simp [handlesToCrosscaps,
          CompletedBlock.boundaryCount, ih]
theorem exists_convertPositiveAnchorHandle {n : ℕ}
    (anchor first second : Fin n)
    (before after : List (CompletedBlock n))
    (hnames :
      (CompletedBlock.sequenceNames
        (CompletedBlock.crosscap anchor false ::
          before ++
            CompletedBlock.handle first second ::
            after)).Nodup)
    (validSource :
      (Dyck.oneFace
        (CompletedBlock.sequenceWord
          (CompletedBlock.crosscap anchor false ::
            before ++
              CompletedBlock.handle first second ::
              after))).IsSurfaceValid) :
    ∃ validTarget :
        (Dyck.oneFace
          (CompletedBlock.sequenceWord
            (CompletedBlock.crosscap anchor false ::
              before ++
                CompletedBlock.crosscap second false ::
                CompletedBlock.crosscap first false ::
                after))).IsSurfaceValid,
      NormalizationEquivalent
        ⟨Dyck.oneFace
          (CompletedBlock.sequenceWord
            (CompletedBlock.crosscap anchor false ::
              before ++
                CompletedBlock.handle first second ::
                after)),
          validSource⟩
        ⟨Dyck.oneFace
          (CompletedBlock.sequenceWord
            (CompletedBlock.crosscap anchor false ::
              before ++
                CompletedBlock.crosscap second false ::
                CompletedBlock.crosscap first false ::
                after)),
          validTarget⟩ := by
  let beforeWord :=
    CompletedBlock.sequenceWord before
  let afterWord :=
    CompletedBlock.sequenceWord after
  have hnames' :
      (anchor ::
        (CompletedBlock.sequenceNames before ++
          first :: second ::
            CompletedBlock.sequenceNames after)).Nodup := by
    simpa [CompletedBlock.names,
      List.append_assoc] using hnames
  rcases List.nodup_cons.mp hnames' with
    ⟨hanchorTail, htailNodup⟩
  have hanchorBeforeNames :
      anchor ∉
        CompletedBlock.sequenceNames before := by
    intro h
    exact hanchorTail (by simp [h])
  have hanchorFirst : anchor ≠ first := by
    intro h
    exact hanchorTail (by simp [h])
  have hanchorSecond : anchor ≠ second := by
    intro h
    exact hanchorTail (by simp [h])
  have hanchorAfterNames :
      anchor ∉
        CompletedBlock.sequenceNames after := by
    intro h
    exact hanchorTail (by simp [h])
  rcases List.nodup_append.mp htailNodup with
    ⟨_, hdistinguishedNodup, hbeforeDistinguished⟩
  rcases List.nodup_cons.mp hdistinguishedNodup with
    ⟨hfirstTail, hsecondTailNodup⟩
  rcases List.nodup_cons.mp hsecondTailNodup with
    ⟨hsecondAfterNames, _⟩
  have hfirstSecond : first ≠ second := by
    intro h
    exact hfirstTail (by simp [h])
  have hfirstAfterNames :
      first ∉
        CompletedBlock.sequenceNames after := by
    intro h
    exact hfirstTail (by simp [h])
  have hfirstBeforeNames :
      first ∉
        CompletedBlock.sequenceNames before := by
    intro h
    exact hbeforeDistinguished first h first
      (by simp) rfl
  have hsecondBeforeNames :
      second ∉
        CompletedBlock.sequenceNames before := by
    intro h
    exact hbeforeDistinguished second h second
      (by simp) rfl
  have hanchorBefore :
      anchor ∉ beforeWord.map edgeOfDart := by
    simpa [beforeWord] using hanchorBeforeNames
  have hanchorAfter :
      anchor ∉ afterWord.map edgeOfDart := by
    simpa [afterWord] using hanchorAfterNames
  have hfirstBefore :
      first ∉ beforeWord.map edgeOfDart := by
    simpa [beforeWord] using hfirstBeforeNames
  have hfirstAfter :
      first ∉ afterWord.map edgeOfDart := by
    simpa [afterWord] using hfirstAfterNames
  have hsecondBefore :
      second ∉ beforeWord.map edgeOfDart := by
    simpa [beforeWord] using hsecondBeforeNames
  have hsecondAfter :
      second ∉ afterWord.map edgeOfDart := by
    simpa [afterWord] using hsecondAfterNames
  have hedgePerm :
      ((CompletedBlock.sequenceWord
        (CompletedBlock.crosscap anchor false ::
          before ++
            CompletedBlock.handle first second ::
            after)).map edgeOfDart).Perm
        ((CompletedBlock.sequenceWord
          (CompletedBlock.crosscap anchor false ::
            before ++
              CompletedBlock.crosscap second false ::
              CompletedBlock.crosscap first false ::
              after)).map edgeOfDart) := by
    rw [List.perm_iff_count]
    intro edge
    simp only [
      CompletedBlock.sequenceWord_cons,
      CompletedBlock.sequenceWord_append,
      CompletedBlock.word,
      dart,
      List.map_append, List.map_cons,
      List.map_nil, edgeOfDart,
      List.count_append, List.count_cons,
      List.count_nil]
    omega
  let validTarget :
      (Dyck.oneFace
        (CompletedBlock.sequenceWord
          (CompletedBlock.crosscap anchor false ::
            before ++
              CompletedBlock.crosscap second false ::
              CompletedBlock.crosscap first false ::
              after))).IsSurfaceValid :=
    Dyck.oneFace_isSurfaceValid_of_edgePerm
      hedgePerm validSource
  have htargetRotated :
      (HandleToCrosscaps.target anchor first second
        beforeWord afterWord).boundary 0 |>.IsRotated
        (CompletedBlock.sequenceWord
          (CompletedBlock.crosscap anchor false ::
            before ++
              CompletedBlock.crosscap second false ::
              CompletedBlock.crosscap first false ::
              after)) := by
    simpa [beforeWord, afterWord,
      CompletedBlock.word, dart,
      List.append_assoc] using
      (HandleToCrosscaps.target_boundary_isRotated_crosscaps
        anchor first second beforeWord afterWord)
  let targetIso :=
    Dyck.oneFaceSignedIsoOfIsRotated htargetRotated
  let validRawTarget :
      (HandleToCrosscaps.target anchor first second
        beforeWord afterWord).IsSurfaceValid :=
    targetIso.symm.isSurfaceValid validTarget
  let validRawSource :
      (HandleToCrosscaps.source anchor first second
        beforeWord afterWord).IsSurfaceValid := by
    simpa [HandleToCrosscaps.source,
      Crosscap.adjacentSource,
      beforeWord, afterWord,
      CompletedBlock.word, dart,
      List.append_assoc] using validSource
  have hraw :=
    HandleToCrosscaps.normalizationEquivalent
      anchor first second beforeWord afterWord
      hanchorFirst hanchorSecond hfirstSecond
      hanchorBefore hanchorAfter
      hfirstBefore hfirstAfter
      hsecondBefore hsecondAfter
      validRawSource validRawTarget
  refine ⟨validTarget, ?_⟩
  have htarget :
      NormalizationEquivalent
        ⟨HandleToCrosscaps.target anchor first second
            beforeWord afterWord,
          validRawTarget⟩
        ⟨Dyck.oneFace
          (CompletedBlock.sequenceWord
            (CompletedBlock.crosscap anchor false ::
              before ++
                CompletedBlock.crosscap second false ::
                CompletedBlock.crosscap first false ::
                after)),
          validTarget⟩ :=
    NormalizationEquivalent.ofSignedIso targetIso
  have hchain := hraw.trans htarget
  simpa [HandleToCrosscaps.source,
    Crosscap.adjacentSource,
    beforeWord, afterWord,
    CompletedBlock.word, dart,
    List.append_assoc] using hchain
theorem exists_convertHandlesAfterAnchor {n : ℕ}
    (anchor : Fin n)
    (before remaining : List (CompletedBlock n))
    (hnames :
      (CompletedBlock.sequenceNames
        (CompletedBlock.crosscap anchor false ::
          before ++ remaining)).Nodup)
    (validSource :
      (Dyck.oneFace
        (CompletedBlock.sequenceWord
          (CompletedBlock.crosscap anchor false ::
            before ++ remaining))).IsSurfaceValid) :
    ∃ validTarget :
        (Dyck.oneFace
          (CompletedBlock.sequenceWord
            (CompletedBlock.crosscap anchor false ::
              before ++ handlesToCrosscaps remaining))).IsSurfaceValid,
      NormalizationEquivalent
        ⟨Dyck.oneFace
          (CompletedBlock.sequenceWord
            (CompletedBlock.crosscap anchor false ::
              before ++ remaining)),
          validSource⟩
        ⟨Dyck.oneFace
          (CompletedBlock.sequenceWord
            (CompletedBlock.crosscap anchor false ::
              before ++ handlesToCrosscaps remaining)),
          validTarget⟩ := by
  induction remaining generalizing before with
  | nil =>
      refine
        ⟨by simpa [handlesToCrosscaps] using validSource,
          ?_⟩
      simpa [handlesToCrosscaps] using
        (NormalizationEquivalent.refl
          (⟨Dyck.oneFace
            (CompletedBlock.sequenceWord
              (CompletedBlock.crosscap anchor false ::
                before ++
                  ([] : List (CompletedBlock n)))),
            validSource⟩ :
            ValidPresentation))
  | cons block remaining ih =>
      cases block with
      | crosscap carrier negative =>
          let block : CompletedBlock n :=
            .crosscap carrier negative
          let witness :=
            ih (before ++ [block])
              (by
                simpa [block, List.append_assoc] using hnames)
              (by
                simpa [block, List.append_assoc] using validSource)
          let validTarget :=
            Classical.choose witness
          have hequivalent :=
            Classical.choose_spec witness
          refine
            ⟨by
              simpa [block, handlesToCrosscaps,
                List.append_assoc] using validTarget,
              ?_⟩
          simpa [block, handlesToCrosscaps,
            List.append_assoc] using hequivalent
      | boundary carrier hole
          carrierNegative holeNegative =>
          let block : CompletedBlock n :=
            .boundary carrier hole
              carrierNegative holeNegative
          let witness :=
            ih (before ++ [block])
              (by
                simpa [block, List.append_assoc] using hnames)
              (by
                simpa [block, List.append_assoc] using validSource)
          let validTarget :=
            Classical.choose witness
          have hequivalent :=
            Classical.choose_spec witness
          refine
            ⟨by
              simpa [block, handlesToCrosscaps,
                List.append_assoc] using validTarget,
              ?_⟩
          simpa [block, handlesToCrosscaps,
            List.append_assoc] using hequivalent
      | handle first second =>
          let firstWitness :=
            exists_convertPositiveAnchorHandle
              anchor first second before remaining
              (by simpa [List.append_assoc] using hnames)
              (by simpa [List.append_assoc] using validSource)
          let validFirst :=
            Classical.choose firstWitness
          have hfirst :=
            Classical.choose_spec firstWitness
          have hnamePerm :
              (CompletedBlock.sequenceNames
                (CompletedBlock.crosscap anchor false ::
                  before ++
                    CompletedBlock.handle first second ::
                    remaining)).Perm
                (CompletedBlock.sequenceNames
                  (CompletedBlock.crosscap anchor false ::
                    before ++
                      CompletedBlock.crosscap second false ::
                      CompletedBlock.crosscap first false ::
                      remaining)) := by
            let nameBefore :=
              [anchor] ++
                CompletedBlock.sequenceNames before
            have hlocal :=
              (List.Perm.swap first second
                (CompletedBlock.sequenceNames remaining)).symm
            simpa [nameBefore, CompletedBlock.names,
              List.append_assoc] using
              (List.Perm.append_left nameBefore hlocal)
          have hfirstNames :
              (CompletedBlock.sequenceNames
                (CompletedBlock.crosscap anchor false ::
                  before ++
                    CompletedBlock.crosscap second false ::
                    CompletedBlock.crosscap first false ::
                    remaining)).Nodup :=
            hnamePerm.nodup
              (by simpa [List.append_assoc] using hnames)
          let restWitness :=
            ih
              (before ++
                [CompletedBlock.crosscap second false,
                  CompletedBlock.crosscap first false])
              (by
                simpa [List.append_assoc] using hfirstNames)
              (by
                simpa [List.append_assoc] using validFirst)
          let validTarget :=
            Classical.choose restWitness
          have hrest :=
            Classical.choose_spec restWitness
          let validTarget' :
              (Dyck.oneFace
                (CompletedBlock.sequenceWord
                  (CompletedBlock.crosscap anchor false ::
                    before ++
                      handlesToCrosscaps
                        (CompletedBlock.handle first second ::
                          remaining)))).IsSurfaceValid := by
            simpa [handlesToCrosscaps,
              List.append_assoc] using validTarget
          have hrest' :
              NormalizationEquivalent
                ⟨Dyck.oneFace
                  (CompletedBlock.sequenceWord
                    (CompletedBlock.crosscap anchor false ::
                      before ++
                        CompletedBlock.crosscap second false ::
                        CompletedBlock.crosscap first false ::
                        remaining)),
                  validFirst⟩
                ⟨Dyck.oneFace
                  (CompletedBlock.sequenceWord
                    (CompletedBlock.crosscap anchor false ::
                      before ++
                        handlesToCrosscaps
                          (CompletedBlock.handle first second ::
                            remaining))),
                  validTarget'⟩ := by
            simpa [handlesToCrosscaps,
              List.append_assoc] using hrest
          refine ⟨validTarget', ?_⟩
          have hchain := hfirst.trans hrest'
          simpa [List.append_assoc] using hchain
theorem exists_crosscap_decomposition {n : ℕ}
    (blocks : List (CompletedBlock n))
    (hcrosscap :
      CompletedBlock.crosscapCount blocks ≠ 0) :
    ∃ before anchor negative after,
      blocks =
        before ++
          CompletedBlock.crosscap anchor negative ::
          after := by
  induction blocks with
  | nil =>
      exact (hcrosscap rfl).elim
  | cons block blocks ih =>
      cases block with
      | crosscap anchor negative =>
          exact ⟨[], anchor, negative, blocks, rfl⟩
      | handle first second =>
          have htail :
              CompletedBlock.crosscapCount blocks ≠ 0 := by
            simpa [CompletedBlock.crosscapCount] using hcrosscap
          rcases ih htail with
            ⟨before, anchor, negative, after, hdecomp⟩
          exact
            ⟨CompletedBlock.handle first second :: before,
              anchor, negative, after, by
                simp [hdecomp]⟩
      | boundary carrier hole
          carrierNegative holeNegative =>
          have htail :
              CompletedBlock.crosscapCount blocks ≠ 0 := by
            simpa [CompletedBlock.crosscapCount] using hcrosscap
          rcases ih htail with
            ⟨before, anchor, negative, after, hdecomp⟩
          exact
            ⟨CompletedBlock.boundary carrier hole
                carrierNegative holeNegative :: before,
              anchor, negative, after, by
                simp [hdecomp]⟩
def negativeCrosscapHeadSignedIso {n : ℕ}
    (anchor : Fin n)
    (tail : List (CompletedBlock n))
    (hanchorTail :
      anchor ∉
        (CompletedBlock.sequenceWord tail).map edgeOfDart) :
    SignedPresentationIso
      (Dyck.oneFace
        (CompletedBlock.sequenceWord
          (CompletedBlock.crosscap anchor true :: tail)))
      (Dyck.oneFace
        (CompletedBlock.sequenceWord
          (CompletedBlock.crosscap anchor false :: tail))) where
  edgeRelabeling := Dyck.reverseEdgeRelabeling anchor
  faceEquiv := Equiv.refl _
  boundary_rotated := by
    intro face
    rw [Dyck.oneFace_boundary, Dyck.oneFace_boundary]
    simp only [CompletedBlock.sequenceWord_cons,
      CompletedBlock.word, List.map_append,
      List.map_cons, List.map_nil, dart,
      Dyck.reverseEdgeRelabeling_neg]
    rw [Dyck.reverseEdgeRelabeling_word
      anchor (CompletedBlock.sequenceWord tail)
      hanchorTail]
theorem exists_normalizeCrosscapHeadOrientation {n : ℕ}
    (anchor : Fin n) (negative : Bool)
    (tail : List (CompletedBlock n))
    (hnames :
      (CompletedBlock.sequenceNames
        (CompletedBlock.crosscap anchor negative ::
          tail)).Nodup)
    (validSource :
      (Dyck.oneFace
        (CompletedBlock.sequenceWord
          (CompletedBlock.crosscap anchor negative ::
            tail))).IsSurfaceValid) :
    ∃ validTarget :
        (Dyck.oneFace
          (CompletedBlock.sequenceWord
            (CompletedBlock.crosscap anchor false ::
              tail))).IsSurfaceValid,
      NormalizationEquivalent
        ⟨Dyck.oneFace
          (CompletedBlock.sequenceWord
            (CompletedBlock.crosscap anchor negative ::
              tail)),
          validSource⟩
        ⟨Dyck.oneFace
          (CompletedBlock.sequenceWord
            (CompletedBlock.crosscap anchor false ::
              tail)),
          validTarget⟩ := by
  cases negative with
  | false =>
      exact
        ⟨validSource,
          NormalizationEquivalent.refl _⟩
  | true =>
      have hnames' :
          (anchor ::
            CompletedBlock.sequenceNames tail).Nodup := by
        simpa [CompletedBlock.names] using hnames
      have hanchorTailNames :=
        (List.nodup_cons.mp hnames').1
      have hanchorTail :
          anchor ∉
            (CompletedBlock.sequenceWord tail).map edgeOfDart := by
        simpa using hanchorTailNames
      let iso :=
        negativeCrosscapHeadSignedIso
          anchor tail hanchorTail
      let validTarget :=
        iso.isSurfaceValid validSource
      exact
        ⟨validTarget,
          NormalizationEquivalent.ofSignedIso iso⟩
structure CrosscapConversionResult
    (terminal : TerminalCompletedWord) where
  target : TerminalCompletedWord
  equivalent :
    NormalizationEquivalent terminal.validPresentation
      target.validPresentation
  handleCount_eq_zero :
    CompletedBlock.handleCount target.blocks = 0
  crosscapCount_eq :
    CompletedBlock.crosscapCount target.blocks =
      CompletedBlock.crosscapCount terminal.blocks +
        2 * CompletedBlock.handleCount terminal.blocks
  boundaryCount_eq :
    CompletedBlock.boundaryCount target.blocks =
      CompletedBlock.boundaryCount terminal.blocks
structure CrosscapDecomposition {n : ℕ}
    (blocks : List (CompletedBlock n)) where
  before : List (CompletedBlock n)
  anchor : Fin n
  negative : Bool
  after : List (CompletedBlock n)
  blocks_eq :
    blocks =
      before ++
        CompletedBlock.crosscap anchor negative ::
        after
noncomputable def chooseCrosscapDecomposition {n : ℕ}
    (blocks : List (CompletedBlock n))
    (hcrosscap :
      CompletedBlock.crosscapCount blocks ≠ 0) :
    CrosscapDecomposition blocks :=
  Classical.choice (by
    rcases exists_crosscap_decomposition
        blocks hcrosscap with
      ⟨before, anchor, negative, after, hdecomp⟩
    exact
      ⟨{ before := before
         anchor := anchor
         negative := negative
         after := after
         blocks_eq := hdecomp }⟩)
noncomputable def convertHandlesOfCrosscap
    (terminal : TerminalCompletedWord)
    (hcrosscap :
      CompletedBlock.crosscapCount terminal.blocks ≠ 0) :
    CrosscapConversionResult terminal := by
  let decomposition :=
    chooseCrosscapDecomposition
      terminal.blocks hcrosscap
  let before := decomposition.before
  let anchor := decomposition.anchor
  let negative := decomposition.negative
  let after := decomposition.after
  have hdecomp :
      terminal.blocks =
        before ++
          CompletedBlock.crosscap anchor negative ::
          after :=
    decomposition.blocks_eq
  let tail := after ++ before
  let rotatedBlocks :=
    CompletedBlock.crosscap anchor negative :: tail
  have hblockPerm :
      terminal.blocks.Perm rotatedBlocks := by
    rw [hdecomp]
    simpa [tail, rotatedBlocks,
      List.append_assoc] using
      (List.isRotated_append
        (l := before)
        (l' :=
          CompletedBlock.crosscap anchor negative ::
            after)).perm
  have hwordRotated :
      (CompletedBlock.sequenceWord terminal.blocks).IsRotated
        (CompletedBlock.sequenceWord rotatedBlocks) := by
    rw [hdecomp]
    simpa [tail, rotatedBlocks,
      List.append_assoc] using
      (List.isRotated_append
        (l := CompletedBlock.sequenceWord before)
        (l' :=
          (CompletedBlock.crosscap anchor negative).word ++
            CompletedBlock.sequenceWord after))
  let rotation :=
    Dyck.oneFaceSignedIsoOfIsRotated hwordRotated
  let validRotated :
      (Dyck.oneFace
        (CompletedBlock.sequenceWord rotatedBlocks)).IsSurfaceValid :=
    rotation.isSurfaceValid terminal.valid
  have hrotatedNames :
      (CompletedBlock.sequenceNames rotatedBlocks).Nodup :=
    (CompletedBlock.sequenceNames_perm hblockPerm).nodup
      terminal.namesNodup
  let orientationWitness :=
    exists_normalizeCrosscapHeadOrientation
      anchor negative tail
      (by
        simpa [rotatedBlocks] using hrotatedNames)
      (by
        simpa [rotatedBlocks] using validRotated)
  let validPositive :=
    Classical.choose orientationWitness
  have horientation :=
    Classical.choose_spec orientationWitness
  have hpositiveNames :
      (CompletedBlock.sequenceNames
        (CompletedBlock.crosscap anchor false ::
          tail)).Nodup := by
    simpa [rotatedBlocks, CompletedBlock.names] using
      hrotatedNames
  let conversionWitness :=
    exists_convertHandlesAfterAnchor
      anchor [] tail
      (by simpa using hpositiveNames)
      (by simpa using validPositive)
  let validConverted :=
    Classical.choose conversionWitness
  have hconversion :=
    Classical.choose_spec conversionWitness
  let convertedBlocks :=
    CompletedBlock.crosscap anchor false ::
      handlesToCrosscaps tail
  have hconvertedNames :
      (CompletedBlock.sequenceNames convertedBlocks).Nodup := by
    have hperm :=
      (handlesToCrosscaps_sequenceNames_perm tail).cons
        anchor
    have hpositiveNames' :
        (anchor ::
          CompletedBlock.sequenceNames tail).Nodup := by
      simpa [CompletedBlock.names] using hpositiveNames
    have htargetNames :=
      hperm.symm.nodup hpositiveNames'
    simpa [convertedBlocks, CompletedBlock.names] using
      htargetNames
  let target : TerminalCompletedWord :=
    { edgeCount := terminal.edgeCount
      blocks := convertedBlocks
      blocksNonempty := by
        simp [convertedBlocks]
      namesNodup := hconvertedNames
      valid := by
        simpa [convertedBlocks] using validConverted }
  have hrotate :
      NormalizationEquivalent terminal.validPresentation
        ⟨Dyck.oneFace
          (CompletedBlock.sequenceWord rotatedBlocks),
          validRotated⟩ := by
    exact NormalizationEquivalent.ofSignedIso rotation
  have htarget :
      (⟨Dyck.oneFace
          (CompletedBlock.sequenceWord convertedBlocks),
        (by
          simpa [convertedBlocks] using validConverted)⟩ :
        ValidPresentation) =
        target.validPresentation := by
    apply ValidPresentation.ext
    rfl
  have hequivalent :
      NormalizationEquivalent terminal.validPresentation
        target.validPresentation := by
    have hchain :=
      hrotate.trans
        (horientation.trans hconversion)
    rw [← htarget]
    simpa [rotatedBlocks, convertedBlocks,
      TerminalCompletedWord.validPresentation] using hchain
  have hcounts :=
    counts_eq_of_perm hblockPerm
  refine
    { target := target
      equivalent := hequivalent
      handleCount_eq_zero := ?_
      crosscapCount_eq := ?_
      boundaryCount_eq := ?_ }
  · simpa [target, convertedBlocks,
      CompletedBlock.handleCount] using
      handleCount_handlesToCrosscaps_eq_zero tail
  · rcases hcounts with
      ⟨hcrosscapCount, hhandleCount, _⟩
    simp only [target, convertedBlocks,
      CompletedBlock.crosscapCount,
      crosscapCount_handlesToCrosscaps]
    simp only [rotatedBlocks,
      CompletedBlock.crosscapCount,
      CompletedBlock.handleCount] at hcrosscapCount hhandleCount
    simp only [tail] at hcrosscapCount hhandleCount ⊢
    omega
  · rcases hcounts with
      ⟨_, _, hboundaryCount⟩
    simp only [target, convertedBlocks,
      CompletedBlock.boundaryCount,
      boundaryCount_handlesToCrosscaps]
    simpa [rotatedBlocks, tail,
      CompletedBlock.boundaryCount] using
      hboundaryCount.symm
def boundaryContextWord {n : ℕ}
    (before after : List (SignedDart (Fin n)))
    (carrier hole : Fin n)
    (carrierNegative holeNegative : Bool) :
    List (SignedDart (Fin n)) :=
  before ++
    (CompletedBlock.boundary carrier hole
      carrierNegative holeNegative).word ++
    after
def negativeBoundaryContextSignedIso {n : ℕ}
    (before after : List (SignedDart (Fin n)))
    (carrier hole : Fin n) (holeNegative : Bool)
    (hcarrierHole : carrier ≠ hole)
    (hcarrierBefore : carrier ∉ before.map edgeOfDart)
    (hcarrierAfter : carrier ∉ after.map edgeOfDart) :
    SignedPresentationIso
      (Dyck.oneFace
        (boundaryContextWord before after
          carrier hole true holeNegative))
      (Dyck.oneFace
        (boundaryContextWord before after
          carrier hole false holeNegative)) where
  edgeRelabeling := Dyck.reverseEdgeRelabeling carrier
  faceEquiv := Equiv.refl _
  boundary_rotated := by
    intro face
    rw [Dyck.oneFace_boundary, Dyck.oneFace_boundary]
    simp only [boundaryContextWord,
      CompletedBlock.word, boundaryLoopWord,
      List.map_append, List.map_cons, List.map_nil]
    rw [
      Dyck.reverseEdgeRelabeling_word carrier
        before hcarrierBefore,
      Dyck.reverseEdgeRelabeling_word carrier
        after hcarrierAfter]
    cases holeNegative with
    | false =>
        have hhole :=
          Dyck.reverseEdgeRelabeling_of_ne
            carrier hole hcarrierHole.symm false
        simp only [Bool.false_eq_true, if_false] at hhole
        simp only [dart, Bool.not_true,
          Dyck.reverseEdgeRelabeling_neg,
          Dyck.reverseEdgeRelabeling_pos] at ⊢
        rw [hhole]
        exact List.IsRotated.refl _
    | true =>
        have hhole :=
          Dyck.reverseEdgeRelabeling_of_ne
            carrier hole hcarrierHole.symm true
        simp only [if_true] at hhole
        simp only [dart, Bool.not_true,
          Dyck.reverseEdgeRelabeling_neg,
          Dyck.reverseEdgeRelabeling_pos] at ⊢
        rw [hhole]
        exact List.IsRotated.refl _
theorem exists_commutePositiveBoundaryAdjacent {n : ℕ}
    (before after : List (CompletedBlock n))
    (carrier hole : Fin n) (holeNegative : Bool)
    (block : CompletedBlock n)
    (hcarrierHole : carrier ≠ hole)
    (hcarrierBefore :
      carrier ∉
        (CompletedBlock.sequenceWord before).map edgeOfDart)
    (hcarrierBlock :
      carrier ∉ block.word.map edgeOfDart)
    (hcarrierAfter :
      carrier ∉
        (CompletedBlock.sequenceWord after).map edgeOfDart)
    (validSource :
      (Dyck.oneFace
        (CompletedBlock.sequenceWord
          (before ++
            CompletedBlock.boundary carrier hole false holeNegative ::
            block :: after))).IsSurfaceValid) :
    ∃ validTarget :
        (Dyck.oneFace
          (CompletedBlock.sequenceWord
            (before ++ block ::
              CompletedBlock.boundary carrier hole false holeNegative ::
              after))).IsSurfaceValid,
      NormalizationEquivalent
        ⟨Dyck.oneFace
          (CompletedBlock.sequenceWord
            (before ++
              CompletedBlock.boundary carrier hole false holeNegative ::
              block :: after)),
          validSource⟩
        ⟨Dyck.oneFace
          (CompletedBlock.sequenceWord
            (before ++ block ::
              CompletedBlock.boundary carrier hole false holeNegative ::
              after)),
          validTarget⟩ := by
  let boundary :=
    CompletedBlock.boundary carrier hole false holeNegative
  let loopBody : List (SignedDart (Fin n)) :=
    [dart hole holeNegative]
  let separating := block.word
  let moved :=
    CompletedBlock.sequenceWord after ++
      CompletedBlock.sequenceWord before
  have hblocks :
      (before ++ boundary :: block :: after).Perm
        (before ++ block :: boundary :: after) := by
    apply List.Perm.append_left
    exact List.Perm.swap block boundary after
  let validTarget :
      (Dyck.oneFace
        (CompletedBlock.sequenceWord
          (before ++ block :: boundary :: after))).IsSurfaceValid :=
    CompletedBlock.sequenceWord_isSurfaceValid_of_perm
      hblocks validSource
  have hsourceRotated :
      CompletedBlock.sequenceWord
          (before ++ boundary :: block :: after) |>.IsRotated
        ((LoopGrouping.source carrier
          loopBody separating moved).boundary 0) := by
    simpa [boundary, loopBody, separating, moved,
      CompletedBlock.word, boundaryLoopWord,
      dart,
      LoopGrouping.source, Dyck.oneFace_boundary_zero,
      List.cons_append, List.append_assoc] using
      (List.isRotated_append
        (l := CompletedBlock.sequenceWord before)
        (l' :=
          boundary.word ++ block.word ++
            CompletedBlock.sequenceWord after))
  let sourceRotation :=
    Dyck.oneFaceSignedIsoOfIsRotated hsourceRotated
  let validLoopSource :
      (LoopGrouping.source carrier
        loopBody separating moved).IsSurfaceValid :=
    sourceRotation.isSurfaceValid validSource
  have hgrouped :=
    LoopGrouping.target_boundary_isRotated_grouped
      carrier loopBody separating moved
  have htargetWordRotated :
      (boundary.word ++
          CompletedBlock.sequenceWord after ++
          CompletedBlock.sequenceWord before ++ block.word).IsRotated
        (CompletedBlock.sequenceWord before ++ block.word ++
          boundary.word ++
          CompletedBlock.sequenceWord after) := by
    simpa [List.append_assoc] using
      (List.isRotated_append
        (l :=
          boundary.word ++
            CompletedBlock.sequenceWord after)
        (l' :=
          CompletedBlock.sequenceWord before ++ block.word))
  have htargetRotated :
      (LoopGrouping.target carrier
          loopBody separating moved).boundary 0 |>.IsRotated
        (CompletedBlock.sequenceWord
          (before ++ block :: boundary :: after)) := by
    apply hgrouped.trans
    simpa [boundary, loopBody, separating, moved,
      CompletedBlock.word, boundaryLoopWord,
      dart,
      List.cons_append, List.append_assoc] using
      htargetWordRotated
  let targetRotation :=
    Dyck.oneFaceSignedIsoOfIsRotated htargetRotated
  let validLoopTarget :
      (LoopGrouping.target carrier
        loopBody separating moved).IsSurfaceValid :=
    targetRotation.symm.isSurfaceValid validTarget
  have hcarrierBody :
      carrier ∉ loopBody.map edgeOfDart := by
    simp [loopBody, hcarrierHole]
  have hcarrierSeparating :
      carrier ∉ separating.map edgeOfDart := by
    simpa [separating] using hcarrierBlock
  have hcarrierMoved :
      carrier ∉ moved.map edgeOfDart := by
    simp [moved, hcarrierAfter, hcarrierBefore]
  have hcommute :=
    LoopGrouping.normalizationEquivalent carrier
      loopBody separating moved
      hcarrierBody hcarrierSeparating hcarrierMoved
      validLoopSource validLoopTarget
  exact
    ⟨validTarget,
      (NormalizationEquivalent.ofSignedIso sourceRotation).trans
        (hcommute.trans
          (NormalizationEquivalent.ofSignedIso targetRotation))⟩
theorem exists_commuteBoundaryAdjacent {n : ℕ}
    (before after : List (CompletedBlock n))
    (carrier hole : Fin n)
    (carrierNegative holeNegative : Bool)
    (block : CompletedBlock n)
    (hcarrierHole : carrier ≠ hole)
    (hcarrierBefore :
      carrier ∉
        (CompletedBlock.sequenceWord before).map edgeOfDart)
    (hcarrierBlock :
      carrier ∉ block.word.map edgeOfDart)
    (hcarrierAfter :
      carrier ∉
        (CompletedBlock.sequenceWord after).map edgeOfDart)
    (validSource :
      (Dyck.oneFace
        (CompletedBlock.sequenceWord
          (before ++
            CompletedBlock.boundary carrier hole
              carrierNegative holeNegative ::
            block :: after))).IsSurfaceValid) :
    ∃ validTarget :
        (Dyck.oneFace
          (CompletedBlock.sequenceWord
            (before ++ block ::
              CompletedBlock.boundary carrier hole
                carrierNegative holeNegative ::
              after))).IsSurfaceValid,
      NormalizationEquivalent
        ⟨Dyck.oneFace
          (CompletedBlock.sequenceWord
            (before ++
              CompletedBlock.boundary carrier hole
                carrierNegative holeNegative ::
              block :: after)),
          validSource⟩
        ⟨Dyck.oneFace
          (CompletedBlock.sequenceWord
            (before ++ block ::
              CompletedBlock.boundary carrier hole
                carrierNegative holeNegative ::
              after)),
          validTarget⟩ := by
  cases carrierNegative with
  | false =>
      simpa using
        exists_commutePositiveBoundaryAdjacent
          before after carrier hole holeNegative block
          hcarrierHole hcarrierBefore hcarrierBlock
          hcarrierAfter validSource
  | true =>
      let sourceIso :=
        negativeBoundaryContextSignedIso
          (CompletedBlock.sequenceWord before)
          (block.word ++
            CompletedBlock.sequenceWord after)
          carrier hole holeNegative hcarrierHole
          hcarrierBefore (by
            simp [hcarrierBlock, hcarrierAfter])
      let validPositiveSource :
          (Dyck.oneFace
            (CompletedBlock.sequenceWord
              (before ++
                CompletedBlock.boundary carrier hole
                  false holeNegative ::
                block :: after))).IsSurfaceValid := by
        have hvalid :=
          sourceIso.isSurfaceValid (by
            simpa [boundaryContextWord,
              List.append_assoc] using validSource)
        simpa [boundaryContextWord,
          List.append_assoc] using hvalid
      let positiveWitness :=
        exists_commutePositiveBoundaryAdjacent
          before after carrier hole holeNegative block
          hcarrierHole hcarrierBefore hcarrierBlock
          hcarrierAfter validPositiveSource
      let validPositiveTarget :=
        Classical.choose positiveWitness
      have hpositive :=
        Classical.choose_spec positiveWitness
      let targetIso :=
        negativeBoundaryContextSignedIso
          (CompletedBlock.sequenceWord before ++ block.word)
          (CompletedBlock.sequenceWord after)
          carrier hole holeNegative hcarrierHole
          (by simp [hcarrierBefore, hcarrierBlock])
          hcarrierAfter
      let validTarget :
          (Dyck.oneFace
            (CompletedBlock.sequenceWord
              (before ++ block ::
                CompletedBlock.boundary carrier hole
                  true holeNegative ::
                after))).IsSurfaceValid := by
        have hvalid :=
          targetIso.symm.isSurfaceValid (by
            simpa [boundaryContextWord,
              List.append_assoc] using validPositiveTarget)
        simpa [boundaryContextWord,
          List.append_assoc] using hvalid
      refine ⟨validTarget, ?_⟩
      have hsource :
          NormalizationEquivalent
            ⟨Dyck.oneFace
              (CompletedBlock.sequenceWord
                (before ++
                  CompletedBlock.boundary carrier hole
                    true holeNegative ::
                  block :: after)),
              validSource⟩
            ⟨Dyck.oneFace
              (CompletedBlock.sequenceWord
                (before ++
                  CompletedBlock.boundary carrier hole
                    false holeNegative ::
                  block :: after)),
              validPositiveSource⟩ := by
        let validRawSource :
            (Dyck.oneFace
              (boundaryContextWord
                (CompletedBlock.sequenceWord before)
                (block.word ++
                  CompletedBlock.sequenceWord after)
                carrier hole true holeNegative)).IsSurfaceValid := by
          simpa [boundaryContextWord,
            List.append_assoc] using validSource
        let validRawTarget :
            (Dyck.oneFace
              (boundaryContextWord
                (CompletedBlock.sequenceWord before)
                (block.word ++
                  CompletedBlock.sequenceWord after)
                carrier hole false holeNegative)).IsSurfaceValid := by
          simpa [boundaryContextWord,
            List.append_assoc] using validPositiveSource
        have hraw :
            NormalizationEquivalent
              ⟨Dyck.oneFace
                (boundaryContextWord
                  (CompletedBlock.sequenceWord before)
                  (block.word ++
                    CompletedBlock.sequenceWord after)
                  carrier hole true holeNegative),
                validRawSource⟩
              ⟨Dyck.oneFace
                (boundaryContextWord
                  (CompletedBlock.sequenceWord before)
                  (block.word ++
                    CompletedBlock.sequenceWord after)
                  carrier hole false holeNegative),
                validRawTarget⟩ :=
          NormalizationEquivalent.ofSignedIso sourceIso
        simpa [boundaryContextWord,
          List.append_assoc] using
          hraw
      have htarget :
          NormalizationEquivalent
            ⟨Dyck.oneFace
              (CompletedBlock.sequenceWord
                (before ++ block ::
                  CompletedBlock.boundary carrier hole
                    false holeNegative ::
                  after)),
              validPositiveTarget⟩
            ⟨Dyck.oneFace
              (CompletedBlock.sequenceWord
                (before ++ block ::
                  CompletedBlock.boundary carrier hole
                    true holeNegative ::
                  after)),
              validTarget⟩ := by
        let validRawNegative :
            (Dyck.oneFace
              (boundaryContextWord
                (CompletedBlock.sequenceWord before ++ block.word)
                (CompletedBlock.sequenceWord after)
                carrier hole true holeNegative)).IsSurfaceValid := by
          simpa [boundaryContextWord,
            List.append_assoc] using validTarget
        let validRawPositive :
            (Dyck.oneFace
              (boundaryContextWord
                (CompletedBlock.sequenceWord before ++ block.word)
                (CompletedBlock.sequenceWord after)
                carrier hole false holeNegative)).IsSurfaceValid := by
          simpa [boundaryContextWord,
            List.append_assoc] using validPositiveTarget
        have hraw :
            NormalizationEquivalent
              ⟨Dyck.oneFace
                (boundaryContextWord
                  (CompletedBlock.sequenceWord before ++ block.word)
                  (CompletedBlock.sequenceWord after)
                  carrier hole false holeNegative),
                validRawPositive⟩
              ⟨Dyck.oneFace
                (boundaryContextWord
                  (CompletedBlock.sequenceWord before ++ block.word)
                  (CompletedBlock.sequenceWord after)
                  carrier hole true holeNegative),
                validRawNegative⟩ :=
          (NormalizationEquivalent.ofSignedIso
            (P := ⟨_, validRawNegative⟩)
            (Q := ⟨_, validRawPositive⟩)
            targetIso).symm
        simpa [boundaryContextWord,
          List.append_assoc] using
          hraw
      exact hsource.trans (hpositive.trans htarget)
theorem exists_commuteBoundaryAdjacent_of_namesNodup {n : ℕ}
    (before after : List (CompletedBlock n))
    (carrier hole : Fin n)
    (carrierNegative holeNegative : Bool)
    (block : CompletedBlock n)
    (hnames :
      (CompletedBlock.sequenceNames
        (before ++
          CompletedBlock.boundary carrier hole
            carrierNegative holeNegative ::
          block :: after)).Nodup)
    (validSource :
      (Dyck.oneFace
        (CompletedBlock.sequenceWord
          (before ++
            CompletedBlock.boundary carrier hole
              carrierNegative holeNegative ::
            block :: after))).IsSurfaceValid) :
    ∃ validTarget :
        (Dyck.oneFace
          (CompletedBlock.sequenceWord
            (before ++ block ::
              CompletedBlock.boundary carrier hole
                carrierNegative holeNegative ::
              after))).IsSurfaceValid,
      NormalizationEquivalent
        ⟨Dyck.oneFace
          (CompletedBlock.sequenceWord
            (before ++
              CompletedBlock.boundary carrier hole
                carrierNegative holeNegative ::
              block :: after)),
          validSource⟩
        ⟨Dyck.oneFace
          (CompletedBlock.sequenceWord
            (before ++ block ::
              CompletedBlock.boundary carrier hole
                carrierNegative holeNegative ::
              after)),
          validTarget⟩ := by
  have hnames' :
      (CompletedBlock.sequenceNames before ++
        carrier :: hole ::
          (block.names ++
            CompletedBlock.sequenceNames after)).Nodup := by
    simpa [CompletedBlock.names,
      List.append_assoc] using hnames
  rcases List.nodup_append.mp hnames' with
    ⟨_, htailNodup, hbeforeTail⟩
  have hcarrierBeforeNames :
      carrier ∉
        CompletedBlock.sequenceNames before := by
    intro hcarrier
    exact hbeforeTail carrier hcarrier carrier
      (by simp) rfl
  have hcarrierTail :=
    (List.nodup_cons.mp htailNodup).1
  have hcarrierHole : carrier ≠ hole := by
    intro h
    exact hcarrierTail (by simp [h])
  have hcarrierBlockNames :
      carrier ∉ block.names := by
    intro hcarrier
    exact hcarrierTail (by
      simp [hcarrier])
  have hcarrierAfterNames :
      carrier ∉
        CompletedBlock.sequenceNames after := by
    intro hcarrier
    exact hcarrierTail (by
      simp [hcarrier])
  apply exists_commuteBoundaryAdjacent
    before after carrier hole
      carrierNegative holeNegative block
      hcarrierHole
  · simpa only [
      CompletedBlock.mem_sequenceWord_edge_iff_mem_sequenceNames] using
      hcarrierBeforeNames
  · simpa only [
      CompletedBlock.mem_map_edgeOfDart_word_iff,
      CompletedBlock.mem_names_iff_mem_edges] using
      hcarrierBlockNames
  · simpa only [
      CompletedBlock.mem_sequenceWord_edge_iff_mem_sequenceNames] using
      hcarrierAfterNames
theorem exists_moveBoundaryAcross {n : ℕ}
    (before middle after : List (CompletedBlock n))
    (carrier hole : Fin n)
    (carrierNegative holeNegative : Bool)
    (hnames :
      (CompletedBlock.sequenceNames
        (before ++
          CompletedBlock.boundary carrier hole
            carrierNegative holeNegative ::
          middle ++ after)).Nodup)
    (validSource :
      (Dyck.oneFace
        (CompletedBlock.sequenceWord
          (before ++
            CompletedBlock.boundary carrier hole
              carrierNegative holeNegative ::
            middle ++ after))).IsSurfaceValid) :
    ∃ validTarget :
        (Dyck.oneFace
          (CompletedBlock.sequenceWord
            (before ++ middle ++
              CompletedBlock.boundary carrier hole
                carrierNegative holeNegative ::
              after))).IsSurfaceValid,
      NormalizationEquivalent
        ⟨Dyck.oneFace
          (CompletedBlock.sequenceWord
            (before ++
              CompletedBlock.boundary carrier hole
                carrierNegative holeNegative ::
              middle ++ after)),
          validSource⟩
        ⟨Dyck.oneFace
          (CompletedBlock.sequenceWord
            (before ++ middle ++
              CompletedBlock.boundary carrier hole
                carrierNegative holeNegative ::
              after)),
          validTarget⟩ := by
  induction middle generalizing before with
  | nil =>
      refine ⟨?_, ?_⟩
      · simpa using validSource
      · simpa using
          (NormalizationEquivalent.refl
            (⟨Dyck.oneFace
              (CompletedBlock.sequenceWord
                (before ++
                  [CompletedBlock.boundary carrier hole
                    carrierNegative holeNegative] ++
                  after)),
              validSource⟩ :
              ValidPresentation))
  | cons block middle ih =>
      let boundary :=
        CompletedBlock.boundary carrier hole
          carrierNegative holeNegative
      let firstWitness :=
        exists_commuteBoundaryAdjacent_of_namesNodup
          before (middle ++ after)
          carrier hole carrierNegative holeNegative block
          (by
            simpa [boundary, List.append_assoc] using hnames)
          (by
            simpa [boundary, List.append_assoc] using validSource)
      let validFirst :=
        Classical.choose firstWitness
      have hfirst :=
        Classical.choose_spec firstWitness
      have hblocks :
          (before ++ boundary :: block :: middle ++ after).Perm
            (before ++ block :: boundary :: middle ++ after) := by
        simpa [List.append_assoc] using
          (List.Perm.append_left before
            (List.Perm.swap block boundary
              (middle ++ after)))
      have hfirstNames :
          (CompletedBlock.sequenceNames
            (before ++ block :: boundary :: middle ++ after)).Nodup :=
        (CompletedBlock.sequenceNames_perm hblocks).nodup
          (by
            simpa [boundary, List.append_assoc] using hnames)
      let restWitness :=
        ih (before ++ [block])
          (by
            simpa [boundary, List.append_assoc] using hfirstNames)
          (by
            simpa [boundary, List.append_assoc] using validFirst)
      let validTarget :=
        Classical.choose restWitness
      have hrest :=
        Classical.choose_spec restWitness
      let validTarget' :
          (Dyck.oneFace
            (CompletedBlock.sequenceWord
              (before ++ block :: middle ++
                boundary :: after))).IsSurfaceValid := by
        simpa [boundary, List.append_assoc] using validTarget
      have hrest' :
          NormalizationEquivalent
            ⟨Dyck.oneFace
              (CompletedBlock.sequenceWord
                (before ++ block ::
                  CompletedBlock.boundary carrier hole
                    carrierNegative holeNegative ::
                  (middle ++ after))),
              validFirst⟩
            ⟨Dyck.oneFace
              (CompletedBlock.sequenceWord
                (before ++ block :: middle ++
                  boundary :: after)),
              validTarget'⟩ := by
        simpa [boundary, List.append_assoc] using hrest
      refine ⟨validTarget', ?_⟩
      have hchain := hfirst.trans hrest'
      simpa [boundary, List.append_assoc] using hchain
theorem exists_sortBoundariesInContext {n : ℕ}
    (before blocks after : List (CompletedBlock n))
    (hnames :
      (CompletedBlock.sequenceNames
        (before ++ blocks ++ after)).Nodup)
    (validSource :
      (Dyck.oneFace
        (CompletedBlock.sequenceWord
          (before ++ blocks ++ after))).IsSurfaceValid) :
    ∃ validTarget :
        (Dyck.oneFace
          (CompletedBlock.sequenceWord
            (before ++ boundariesLast blocks ++
              after))).IsSurfaceValid,
      NormalizationEquivalent
        ⟨Dyck.oneFace
          (CompletedBlock.sequenceWord
            (before ++ blocks ++ after)),
          validSource⟩
        ⟨Dyck.oneFace
          (CompletedBlock.sequenceWord
            (before ++ boundariesLast blocks ++
              after)),
          validTarget⟩ := by
  induction blocks generalizing before with
  | nil =>
      refine
        ⟨by
          simpa [boundariesLast, closedBlocks,
            boundaryBlocks] using validSource,
          ?_⟩
      simpa [boundariesLast, closedBlocks,
        boundaryBlocks] using
        (NormalizationEquivalent.refl
          (⟨Dyck.oneFace
            (CompletedBlock.sequenceWord
              (before ++ ([] : List (CompletedBlock n)) ++
                after)),
            validSource⟩ :
            ValidPresentation))
  | cons block blocks ih =>
      cases block with
      | crosscap carrier negative =>
          let block : CompletedBlock n :=
            .crosscap carrier negative
          let witness :=
            ih (before ++ [block])
              (by
                simpa [block, List.append_assoc] using hnames)
              (by
                simpa [block, List.append_assoc] using validSource)
          let validTarget :=
            Classical.choose witness
          have hequivalent :=
            Classical.choose_spec witness
          refine
            ⟨by
              simpa [block, boundariesLast, closedBlocks,
                boundaryBlocks, isBoundary,
                List.append_assoc] using validTarget,
              ?_⟩
          simpa [block, boundariesLast, closedBlocks,
            boundaryBlocks, isBoundary,
            List.append_assoc] using hequivalent
      | handle first second =>
          let block : CompletedBlock n :=
            .handle first second
          let witness :=
            ih (before ++ [block])
              (by
                simpa [block, List.append_assoc] using hnames)
              (by
                simpa [block, List.append_assoc] using validSource)
          let validTarget :=
            Classical.choose witness
          have hequivalent :=
            Classical.choose_spec witness
          refine
            ⟨by
              simpa [block, boundariesLast, closedBlocks,
                boundaryBlocks, isBoundary,
                List.append_assoc] using validTarget,
              ?_⟩
          simpa [block, boundariesLast, closedBlocks,
            boundaryBlocks, isBoundary,
            List.append_assoc] using hequivalent
      | boundary carrier hole carrierNegative holeNegative =>
          let boundary : CompletedBlock n :=
            .boundary carrier hole
              carrierNegative holeNegative
          let tailWitness :=
            ih (before ++ [boundary])
              (by
                simpa [boundary, List.append_assoc] using hnames)
              (by
                simpa [boundary, List.append_assoc] using validSource)
          let validTail :=
            Classical.choose tailWitness
          have htail :=
            Classical.choose_spec tailWitness
          have hcontextPerm :
              (before ++ boundary :: blocks ++ after).Perm
                ((before ++ [boundary]) ++
                  boundariesLast blocks ++ after) := by
            simpa [List.append_assoc] using
              (boundariesLastInContext_perm
                (before ++ [boundary]) blocks after).symm
          have htailNames :
              (CompletedBlock.sequenceNames
                ((before ++ [boundary]) ++
                  boundariesLast blocks ++ after)).Nodup :=
            (CompletedBlock.sequenceNames_perm hcontextPerm).nodup
              (by
                simpa [boundary, List.append_assoc] using hnames)
          let moveWitness :=
            exists_moveBoundaryAcross
              before (closedBlocks blocks)
              (boundaryBlocks blocks ++ after)
              carrier hole carrierNegative holeNegative
              (by
                simpa [boundary, boundariesLast,
                  List.append_assoc] using htailNames)
              (by
                simpa [boundary, boundariesLast,
                  List.append_assoc] using validTail)
          let validTarget :=
            Classical.choose moveWitness
          have hmove :=
            Classical.choose_spec moveWitness
          let validTarget' :
              (Dyck.oneFace
                (CompletedBlock.sequenceWord
                  (before ++
                    boundariesLast
                      (CompletedBlock.boundary carrier hole
                        carrierNegative holeNegative ::
                        blocks) ++
                    after))).IsSurfaceValid := by
            simpa [boundary, boundariesLast, closedBlocks,
              boundaryBlocks, List.filter_cons, isBoundary,
              List.append_assoc] using validTarget
          have hmove' :
              NormalizationEquivalent
                ⟨Dyck.oneFace
                  (CompletedBlock.sequenceWord
                    ((before ++ [boundary]) ++
                      boundariesLast blocks ++ after)),
                  validTail⟩
                ⟨Dyck.oneFace
                  (CompletedBlock.sequenceWord
                    (before ++
                      boundariesLast
                        (CompletedBlock.boundary carrier hole
                          carrierNegative holeNegative ::
                          blocks) ++
                      after)),
                  validTarget'⟩ := by
            simpa [boundary, boundariesLast, closedBlocks,
              boundaryBlocks, List.filter_cons, isBoundary,
              List.append_assoc] using hmove
          refine ⟨validTarget', ?_⟩
          have hchain := htail.trans hmove'
          simpa [boundary, List.append_assoc] using hchain
noncomputable def boundariesLastWord
    (terminal : TerminalCompletedWord) :
    TerminalCompletedWord where
  edgeCount := terminal.edgeCount
  blocks := boundariesLast terminal.blocks
  blocksNonempty := by
    intro hnil
    apply terminal.blocksNonempty
    have hperm :=
      boundariesLast_perm terminal.blocks
    rw [hnil] at hperm
    exact hperm.symm.eq_nil
  namesNodup := by
    exact
      (CompletedBlock.sequenceNames_perm
        (boundariesLast_perm terminal.blocks).symm).nodup
          terminal.namesNodup
  valid := by
    exact
      CompletedBlock.sequenceWord_isSurfaceValid_of_perm
        (boundariesLast_perm terminal.blocks).symm
        terminal.valid
theorem boundariesLastWord_normalForm
    (terminal : TerminalCompletedWord) :
    (boundariesLastWord terminal).normalForm =
      terminal.normalForm :=
  normalForm_eq_of_perm
    (boundariesLast_perm terminal.blocks)
theorem normalizationEquivalent_boundariesLastWord
    (terminal : TerminalCompletedWord) :
    NormalizationEquivalent terminal.validPresentation
      (boundariesLastWord terminal).validPresentation := by
  let witness :=
    exists_sortBoundariesInContext
      ([] : List (CompletedBlock terminal.edgeCount))
      terminal.blocks []
      (by simpa using terminal.namesNodup)
      (by simpa using terminal.valid)
  let validTarget :=
    Classical.choose witness
  have hequivalent :=
    Classical.choose_spec witness
  simpa [TerminalCompletedWord.validPresentation,
    boundariesLastWord] using hequivalent
theorem crosscapConversionResult_normalForm_eq
    (terminal : TerminalCompletedWord)
    (hcrosscap :
      CompletedBlock.crosscapCount terminal.blocks ≠ 0)
    (conversion : CrosscapConversionResult terminal) :
    conversion.target.normalForm =
      terminal.normalForm := by
  simp [TerminalCompletedWord.normalForm,
    CompletedBlock.normalForm, hcrosscap,
    conversion.handleCount_eq_zero,
    conversion.crosscapCount_eq,
    conversion.boundaryCount_eq]
theorem terminalCompletedNormalizer :
    TerminalCompletedNormalizer where
  equivalent terminal := by
    by_cases hcrosscap :
        CompletedBlock.crosscapCount terminal.blocks = 0
    · let ordered := boundariesLastWord terminal
      have hcounts :
          CompletedBlock.crosscapCount ordered.blocks =
              CompletedBlock.crosscapCount terminal.blocks ∧
            CompletedBlock.handleCount ordered.blocks =
              CompletedBlock.handleCount terminal.blocks ∧
            CompletedBlock.boundaryCount ordered.blocks =
              CompletedBlock.boundaryCount terminal.blocks := by
        simpa [ordered, boundariesLastWord] using
          counts_eq_of_perm
            (boundariesLast_perm terminal.blocks)
      have horderedCrosscap :
          CompletedBlock.crosscapCount ordered.blocks = 0 := by
        rw [hcounts.1, hcrosscap]
      have hshape :
          blockKinds ordered.blocks =
            List.replicate
                (CompletedBlock.handleCount ordered.blocks)
                BlockKind.handle ++
              List.replicate
                (CompletedBlock.boundaryCount ordered.blocks)
                BlockKind.boundary := by
        change
          blockKinds (boundariesLast terminal.blocks) =
            List.replicate
                (CompletedBlock.handleCount
                  (boundariesLast terminal.blocks))
                BlockKind.handle ++
              List.replicate
                (CompletedBlock.boundaryCount
                  (boundariesLast terminal.blocks))
                BlockKind.boundary
        rw [(counts_eq_of_perm
              (boundariesLast_perm terminal.blocks)).2.1,
          (counts_eq_of_perm
              (boundariesLast_perm terminal.blocks)).2.2]
        exact
          blockKinds_boundariesLast_of_crosscapCount_eq_zero
            terminal.blocks hcrosscap
      let result :=
        orientableOrderedResult ordered
          horderedCrosscap hshape
      have hresultNormalForm :
          result.normalForm = terminal.normalForm := by
        change ordered.normalForm = terminal.normalForm
        exact boundariesLastWord_normalForm terminal
      have htarget :
          canonicalValidPresentation result.normalForm
              result.admissible =
            canonicalValidPresentation terminal.normalForm
              terminal.admissible := by
        apply ValidPresentation.ext
        simp only [canonicalValidPresentation_presentation]
        exact congrArg NormalForm.canonicalPresentation
          hresultNormalForm
      have horderedEquivalent :
          NormalizationEquivalent ordered.validPresentation
            (canonicalValidPresentation terminal.normalForm
              terminal.admissible) := by
        rw [← htarget]
        exact result.equivalent
      exact
        (normalizationEquivalent_boundariesLastWord terminal).trans
          horderedEquivalent
    · let conversion :=
        convertHandlesOfCrosscap terminal hcrosscap
      let ordered :=
        boundariesLastWord conversion.target
      have hcounts :
          CompletedBlock.crosscapCount ordered.blocks =
              CompletedBlock.crosscapCount
                conversion.target.blocks ∧
            CompletedBlock.handleCount ordered.blocks =
              CompletedBlock.handleCount
                conversion.target.blocks ∧
            CompletedBlock.boundaryCount ordered.blocks =
              CompletedBlock.boundaryCount
                conversion.target.blocks := by
        simpa [ordered, boundariesLastWord] using
          counts_eq_of_perm
            (boundariesLast_perm conversion.target.blocks)
      have horderedHandle :
          CompletedBlock.handleCount ordered.blocks = 0 := by
        rw [hcounts.2.1]
        exact conversion.handleCount_eq_zero
      have horderedCrosscap :
          CompletedBlock.crosscapCount ordered.blocks ≠ 0 := by
        rw [hcounts.1, conversion.crosscapCount_eq]
        omega
      have hshape :
          blockKinds ordered.blocks =
            List.replicate
                (CompletedBlock.crosscapCount ordered.blocks)
                BlockKind.crosscap ++
              List.replicate
                (CompletedBlock.boundaryCount ordered.blocks)
                BlockKind.boundary := by
        change
          blockKinds (boundariesLast conversion.target.blocks) =
            List.replicate
                (CompletedBlock.crosscapCount
                  (boundariesLast conversion.target.blocks))
                BlockKind.crosscap ++
              List.replicate
                (CompletedBlock.boundaryCount
                  (boundariesLast conversion.target.blocks))
                BlockKind.boundary
        rw [(counts_eq_of_perm
              (boundariesLast_perm
                conversion.target.blocks)).1,
          (counts_eq_of_perm
              (boundariesLast_perm
                conversion.target.blocks)).2.2]
        exact
          blockKinds_boundariesLast_of_handleCount_eq_zero
            conversion.target.blocks
            conversion.handleCount_eq_zero
      let result :=
        nonOrientableOrderedResult ordered
          horderedHandle horderedCrosscap hshape
      have hconversionNormalForm :
          conversion.target.normalForm =
            terminal.normalForm :=
        crosscapConversionResult_normalForm_eq
          terminal hcrosscap conversion
      have hresultNormalForm :
          result.normalForm = terminal.normalForm := by
        change ordered.normalForm = terminal.normalForm
        exact
          (boundariesLastWord_normalForm
            conversion.target).trans hconversionNormalForm
      have htarget :
          canonicalValidPresentation result.normalForm
              result.admissible =
            canonicalValidPresentation terminal.normalForm
              terminal.admissible := by
        apply ValidPresentation.ext
        simp only [canonicalValidPresentation_presentation]
        exact congrArg NormalForm.canonicalPresentation
          hresultNormalForm
      have horderedEquivalent :
          NormalizationEquivalent ordered.validPresentation
            (canonicalValidPresentation terminal.normalForm
              terminal.admissible) := by
        rw [← htarget]
        exact result.equivalent
      exact
        conversion.equivalent.trans
          ((normalizationEquivalent_boundariesLastWord
            conversion.target).trans horderedEquivalent)
end TerminalNormalization
end Pairing
end WordReduction
end FiniteCyclicPresentation
end LeanEval.Topology.ClassificationOfSurfaces
end


section
open LeanEval.Topology.ClassificationOfSurfaces
open FiniteCyclicPresentation
open SurfaceCellComplex (SignedDart)
namespace SurfaceWordAlphabet
def asDart {n : ℕ} (a : Fin n × Bool) : SignedDart (Fin n) :=
  if a.2 then .neg a.1 else .pos a.1
end SurfaceWordAlphabet
end
section
open LeanEval.Topology.ClassificationOfSurfaces FiniteCyclicPresentation
open SurfaceCellComplex (SignedDart)
namespace PoincareRawPolygon
open Set
noncomputable section
abbrev L (n : ℕ) := Fin n × Bool
abbrev Ws (n : ℕ) := List (List (L n))
abbrev Family := Σ n : ℕ, Ws n
abbrev Face {n : ℕ} (w : Ws n) := Fin w.length
def code {n : ℕ} : SignedDart (Fin n) → Fin n × Bool
  | .pos e => (e,false)
  | .neg e => (e,true)
theorem code_fst {n : ℕ} (d : SignedDart (Fin n)) : (code d).1 = edgeOfDart d := by cases d <;> rfl
variable (P : FiniteCyclicPresentation)
def words : Ws P.edgeCount := P.faces.map (List.map code)
def fi : P.Face ≃ Face (words P) := finCongr (by simp [words])
theorem word_eq (f : P.Face) : (words P).get (fi P f) = (P.boundary f).map code := by
  change (P.faces.map (List.map code))[f.val] = _
  rw [List.getElem_map]
  rfl
abbrev raw (P : FiniteCyclicPresentation) : Family := ⟨P.edgeCount,words P⟩
theorem read_code {n : ℕ} (d : SignedDart (Fin n)) : SurfaceWordAlphabet.asDart (code d) = d := by cases d <;> rfl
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
end
end PoincareRawPolygon
end
section
open LeanEval.Topology.ClassificationOfSurfaces FiniteCyclicPresentation
namespace PoincareRawPolygon
noncomputable section
def elementary (X Y : Family) := good X ∧ good Y ∧
  (RIso X Y ∨ (∃ e : Fin X.1, Y = expand X e) ∨ RCut (fun A B => A≠[] ∨ B≠[]) X Y)
abbrev reachable := Relation.EqvGen elementary
theorem from_iso {P Q : FiniteCyclicPresentation} (vp : P.IsSurfaceValid) (vq : Q.IsSurfaceValid)
    (iso : UnorientedPresentationIso P Q) : reachable (raw P) (raw Q) :=
  .rel _ _ ⟨good_of_valid P vp,good_of_valid Q vq,Or.inl ((RIso_iff P Q).mpr ⟨iso⟩)⟩
theorem from_cut {P : FiniteCyclicPresentation} (vp : P.IsSurfaceValid) (c : P2Cut P)
    (ne : c.left≠[] ∨ c.right≠[]) : reachable (raw P) (raw (P2.split P c)) := by
  apply Relation.EqvGen.rel
  refine ⟨good_of_valid P vp,good_of_valid _ (P2.split_isSurfaceValid P c vp),
    Or.inr (Or.inr ⟨fi P c.face.face,c.face.orientation,c.left.map code,c.right.map code,?_,?_,raw_cut P c⟩)⟩
  · change (orient _ ((words P).get (fi P c.face.face))).IsRotated _
    rw [word_eq,orient_code]
    simpa only [orientedBoundary,List.map_append] using c.boundary_rotated.map code
  · exact ne.imp (fun h e => h (List.map_eq_nil_iff.mp e)) (fun h e => h (List.map_eq_nil_iff.mp e))
theorem from_substep {P Q : FiniteCyclicPresentation} (vp : P.IsSurfaceValid) (st : SubdivisionStep P Q) :
    reachable (raw P) (raw Q) := by
  have vq := st.isSurfaceValid vp
  rcases st with ⟨iso⟩ | ⟨e,⟨iso⟩⟩ | ⟨c,cut,⟨iso⟩⟩
  · exact from_iso vp vq (.ofSignedPresentationIso iso.some)
  · let vm := P1.expand_isSurfaceValid P e vp
    apply Relation.EqvGen.trans _ (raw (P1.expand P e)) _
    · exact .rel _ _ ⟨good_of_valid _ vp,good_of_valid _ vm,Or.inr (Or.inl ⟨e,raw_expand P e⟩)⟩
    · exact from_iso vm vq (.ofSignedPresentationIso iso)
  · let vm := P2.split_isSurfaceValid P c vp
    apply Relation.EqvGen.trans _ (raw (P2.split P c)) _
    · apply from_cut vp c
      rcases cut with ok | empty
      · exact Or.inl ok.1
      · exact ((vp.2.1 c.face.face) (empty.boundary_eq_nil _)).elim
    · exact from_iso vm vq (.ofSignedPresentationIso iso)
theorem from_subdivision {P Q : FiniteCyclicPresentation} (vp : P.IsSurfaceValid) (sub : Subdivides P Q) :
  reachable (raw P) (raw Q) := by
  induction sub with
  | refl => exact .refl _
  | tail prev st ih => exact .trans _ _ _ ih (from_substep (Subdivides.isSurfaceValid prev vp) st)
theorem from_step {P Q : ValidPresentation} (st : NormalizationStep P Q) :
  reachable (raw P.presentation) (raw Q.presentation) := by
  cases st with
  | commonSubdivision h =>
    obtain ⟨R,hP,hQ⟩ := h
    exact .trans _ _ _ (from_subdivision P.valid hP) (.symm _ _ (from_subdivision Q.valid hQ))
  | unoriented h =>
    rcases h with ⟨iso⟩|⟨iso⟩
    · exact from_iso P.valid Q.valid iso.some
    · exact .symm _ _ (from_iso Q.valid P.valid iso.some)
  | oneSidedP2 c h =>
    apply from_cut P.valid c
    rcases h with h|h
    · exact Or.inr (List.ne_nil_of_length_pos h.2)
    · exact Or.inl (List.ne_nil_of_length_pos h.1)
theorem from_chain {P Q : ValidPresentation} (chain : NormalizationEquivalent P Q) :
    reachable (raw P.presentation) (raw Q.presentation) := by
  induction chain with
  | rel p q h => exact from_step h
  | refl p => exact .refl _
  | symm p q _ ih => exact .symm _ _ ih
  | trans p q r _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
end
end PoincareRawPolygon
end
section
open LeanEval.Topology.ClassificationOfSurfaces FiniteCyclicPresentation NormalForm
open SurfaceCellComplex (SignedDart)
namespace PoincareRawPolygon
noncomputable section
def canon (X : Family) (o : Bool) (p n : ℕ) := ∃ f : Fin X.1 ↪ ℕ,
    X.2.map (List.map (fun s => (f s.1,s.2))) = [
      (List.range p).flatMap (fun i => if o then [(2*i,false),(2*i+1,false),(2*i,true),(2*i+1,true)] else [(i,false),(i,false)]) ++
      (List.range n).flatMap (fun i => let c := (if o then 2*p else p)+2*i; [(c,false),(c+1,false),(c,true)])]
def orCode {p n : ℕ} : OrientableEdge p n → ℕ
  | .a i => 2*i
  | .b i => 2*i+1
  | .c i => 2*p+2*i
  | .h i => 2*p+2*i+1
def nonCode {p n : ℕ} : NonOrientableEdge p n → ℕ
  | .a i => i
  | .c i => p+2*i
  | .h i => p+2*i+1
theorem or_inj {p n : ℕ} : Function.Injective (@orCode p n) := by
  rintro (⟨i⟩|⟨i⟩|⟨i⟩|⟨i⟩) (⟨j⟩|⟨j⟩|⟨j⟩|⟨j⟩) h <;>
    simp only [orCode] at h <;> first | congr 1; exact Fin.ext (by omega) | exfalso; have := i.isLt; have := j.isLt; omega
theorem non_inj {p n : ℕ} : Function.Injective (@nonCode p n) := by
  rintro (⟨i⟩|⟨i⟩|⟨i⟩) (⟨j⟩|⟨j⟩|⟨j⟩) h <;>
    simp only [nonCode] at h <;> first | congr 1; exact Fin.ext (by omega) | exfalso; have := i.isLt; have := j.isLt; omega
def label {E : Type} [Fintype E] (f : E ↪ ℕ) : Fin (Fintype.card E) ↪ ℕ :=
  (Fintype.equivFin E).symm.toEmbedding.trans f
def nameDart {E : Type} (f : E → ℕ) : SignedDart E → ℕ × Bool
  | .pos a => (f a,false)
  | .neg a => (f a,true)
theorem names {E : Type} [Fintype E] (f : E ↪ ℕ) (v : List (SignedDart E)) :
  (raw (ofOneFaceWord v)).2.map (List.map (fun s => (label f s.1,s.2))) = [v.map (nameDart f)] := by
  change [((v.map (SignedDart.mapEquiv (Fintype.equivFin E))).map code).map (fun s => (label f s.1,s.2))] = _
  simp only [List.map_map,Function.comp_def,List.cons.injEq,and_true]
  apply List.map_congr_left
  rintro (⟨a⟩|⟨a⟩) _
  all_goals simp [nameDart,label,SignedDart.mapEquiv,code]
theorem ofFn_flat {α : Type*} (n : ℕ) (f : ℕ → List α) :
    (List.ofFn (fun i : Fin n => f i.val)).flatten = (List.range n).flatMap f := by
  have hh : List.ofFn (fun i : Fin n => f i.val) = (List.range n).map f := by
    apply List.ext_getElem
    · simp
    · intro j hj hk; simp
  rw [hh]
  induction List.range n with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.flatten_cons,List.flatMap_cons,ih]
theorem orient_canon (p n : ℕ) : canon (raw (.ofOneFaceWord (orientableBoundaryWord p n))) true p n := by
  let nm : OrientableEdge p n ↪ ℕ := ⟨orCode,or_inj⟩
  refine ⟨label nm,?_⟩
  rw [names nm]
  simp only [orientableBoundaryWord,List.map_append,List.map_flatten,List.map_ofFn,if_true]
  congr 2
  · exact ofFn_flat p (fun i => [(2*i,false),(2*i+1,false),(2*i,true),(2*i+1,true)])
  · exact ofFn_flat n (fun i => [(2*p+2*i,false),(2*p+2*i+1,false),(2*p+2*i,true)])
theorem non_canon (p n : ℕ) : canon (raw (.ofOneFaceWord (nonOrientableBoundaryWord p n))) false p n := by
  let nm : NonOrientableEdge p n ↪ ℕ := ⟨nonCode,non_inj⟩
  refine ⟨label nm,?_⟩
  rw [names nm]
  simp only [nonOrientableBoundaryWord,List.map_append,List.map_flatten,List.map_ofFn,Bool.false_eq_true,if_false]
  congr 2
  · exact ofFn_flat p (fun i => [(i,false),(i,false)])
  · exact ofFn_flat n (fun i => [(p+2*i,false),(p+2*i+1,false),(p+2*i,true)])
end
end PoincareRawPolygon
end
section
open LeanEval.Topology.ClassificationOfSurfaces FiniteCyclicPresentation WordReduction WordReduction.Pairing
open SurfaceCellComplex (SignedDart)
namespace PoincareRawPolygon
noncomputable section
def spine {n : ℕ} (v : List (L n)) := (v.take ((v.length+1)/2)).map Prod.fst
def completeShape {n : ℕ} (v : List (L n)) := ∃ a b : L n,
  v=[a,a] ∨ v=[a,b,(a.1,!a.2)] ∨ v=[(a.1,false),(b.1,false),(a.1,true),(b.1,true)]
def completed (X : Family) := ∃ t : List (List (L X.1)), X.2=[t.flatten] ∧
    (t.flatMap spine).Nodup ∧ ∀ v ∈ t, completeShape v
def encodeBlock {n} (b : CompletedBlock n) := b.word.map code
theorem spine_block {n} (b : CompletedBlock n) : spine (encodeBlock b)=b.names := by
  cases b with
  | crosscap a s => cases s <;> norm_num [spine,encodeBlock,CompletedBlock.word,CompletedBlock.names,dart,code]
  | handle a b => norm_num [spine,encodeBlock,CompletedBlock.word,CompletedBlock.names,code]
  | boundary a b s t => cases s <;> cases t <;> norm_num [spine,encodeBlock,CompletedBlock.word,CompletedBlock.names,boundaryLoopWord,dart,code]
theorem complete_iff {n} (v : List (L n)) : completeShape v ↔ ∃ b : CompletedBlock n, encodeBlock b=v := by
  constructor
  · rintro ⟨a,b,rfl | rfl | rfl⟩
    · exact ⟨.crosscap a.1 a.2,by rcases a with ⟨a,s⟩; cases s <;> rfl⟩
    · exact ⟨.boundary a.1 b.1 a.2 b.2,by rcases a with ⟨a,s⟩; rcases b with ⟨b,t⟩; cases s <;> cases t <;> rfl⟩
    · exact ⟨.handle a.1 b.1,rfl⟩
  · rintro ⟨b,rfl⟩
    cases b with
    | crosscap a s => exact ⟨(a,s),(a,s),Or.inl (by cases s <;> rfl)⟩
    | handle a b => exact ⟨(a,false),(b,false),Or.inr (Or.inr rfl)⟩
    | boundary a b s t => exact ⟨(a,s),(b,t),Or.inr (Or.inl (by cases s <;> cases t <;> rfl))⟩
private theorem choice_list {α β : Type*} {f : α → β} (t : List β) (mem : ∀ v ∈ t, ∃ a, f a=v) :
    ∃ bs : List α, bs.map f=t := by
  induction t with
  | nil => exact ⟨[],rfl⟩
  | cons y ys ih =>
    obtain ⟨a,rfl⟩ := mem y (by simp)
    obtain ⟨as,rfl⟩ := ih (fun x h => mem x (List.mem_cons_of_mem _ h))
    exact ⟨a::as,rfl⟩
theorem block_words {n} (bs : List (CompletedBlock n)) :
  (CompletedBlock.sequenceWord bs).map code = (bs.map encodeBlock).flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simpa [CompletedBlock.sequenceWord,List.map_append,encodeBlock] using congrArg (fun l => encodeBlock b ++ l) ih
theorem block_names {n} (bs : List (CompletedBlock n)) :
  (bs.map encodeBlock).flatMap spine = CompletedBlock.sequenceNames bs := by
  simp [CompletedBlock.sequenceNames,List.flatMap_def,List.map_map,Function.comp_def,spine_block]
theorem completed_surjective (X : Family) (v : good X) (h : completed X) :
    ∃ t : TerminalCompletedWord, raw t.validPresentation.presentation = X := by
  rcases X with ⟨n,f⟩
  rcases h with ⟨t,ht,hn,ha⟩
  obtain ⟨bs,rfl⟩ := choice_list t (fun b hb => (complete_iff b).mp (ha b hb))
  let W := CompletedBlock.sequenceWord bs
  have eq : raw (Dyck.oneFace W) = ⟨n,f⟩ := by
    change (⟨n,[W.map code]⟩ : Family)=_
    rw [show W.map code = _ from block_words bs,←ht]
  have valid := valid_of_good (Dyck.oneFace W) (eq.symm ▸ v)
  have ne : bs≠[] := by
    rintro rfl
    exact valid.2.1 0 rfl
  exact ⟨⟨n,bs,ne,(block_names bs) ▸ hn,valid⟩,eq⟩
end
end PoincareRawPolygon
end
section
open LeanEval.Topology.ClassificationOfSurfaces FiniteCyclicPresentation NormalForm
open WordReduction.Pairing
namespace PoincareRawPolygon
/-- Sort completed surface blocks, preserving the raw desk move chain. A nonempty
completed block list is always a handle, crosscap, or boundary presentation. -/
theorem completed_ordering (t : TerminalCompletedWord) :
    ∃ Y o p n, (1≤p ∨ o=true ∧ 1≤n) ∧ canon Y o p n ∧
      reachable (raw t.validPresentation.presentation) Y := by
  have chain := TerminalNormalization.terminalCompletedNormalizer.equivalent t
  have reach := from_chain chain
  have adm := t.admissible
  have nonsphere : t.normalForm ≠ .sphere := by
    unfold TerminalCompletedWord.normalForm CompletedBlock.normalForm
    split <;> simp
  change reachable (raw t.validPresentation.presentation) (raw (canonicalPresentation t.normalForm)) at reach
  cases h : t.normalForm with
  | sphere => exact (nonsphere h).elim
  | orientable p n =>
    rw [h] at reach adm
    exact ⟨_,true,p,n,adm.imp_right (fun q => ⟨rfl,q⟩),orient_canon _ _,reach⟩
  | nonOrientable p n =>
    rw [h] at reach adm
    exact ⟨_,false,p,n,Or.inl adm,non_canon _ _,reach⟩
end PoincareRawPolygon
end
section
namespace TerminalDesk
theorem solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R2_H1_R1.H4 := by
  intro X good blocks
  obtain ⟨terminal,eq⟩ := PoincareRawPolygon.completed_surjective X good blocks
  exact eq ▸ PoincareRawPolygon.completed_ordering terminal
end TerminalDesk
end
theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R2_H1_R1.H4 := TerminalDesk.solution
