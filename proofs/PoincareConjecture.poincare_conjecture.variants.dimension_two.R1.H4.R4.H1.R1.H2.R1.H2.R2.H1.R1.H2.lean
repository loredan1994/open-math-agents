import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
# Normalize signed polygon words by elementary surface moves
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
abbrev SignedWord (n : ℕ) := List (SurfaceCellComplex.SignedDart (Fin n))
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
@[simp]
theorem mapEquiv_pos {α β : Type*} (e : α ≃ β) (a : α) :
    mapEquiv e (.pos a) = .pos (e a) :=
  rfl
@[simp]
theorem mapEquiv_neg {α β : Type*} (e : α ≃ β) (a : α) :
    mapEquiv e (.neg a) = .neg (e a) :=
  rfl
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
theorem emptyWordSphere_boundary (f : emptyWordSphere.Face) :
    emptyWordSphere.boundary f = [] := by
  simp [boundary, emptyWordSphere]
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
    SignedDart (Fin n) → SignedWord (n + 1)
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
theorem expandDart_pos_of_ne {n : ℕ} {a e : Fin n} (h : e ≠ a) :
    expandDart a (.pos e) = [.pos e.castSucc] := by
  simp [expandDart, h]
theorem expandDart_neg_of_ne {n : ℕ} {a e : Fin n} (h : e ≠ a) :
    expandDart a (.neg e) = [.neg e.castSucc] := by
  simp [expandDart, h]
def contractDart {n : ℕ} :
    SignedDart (Fin (n + 1)) → Option (SignedDart (Fin n))
  | .pos e => Fin.lastCases none (fun b ↦ some (.pos b)) e
  | .neg e => Fin.lastCases none (fun b ↦ some (.neg b)) e
@[simp]
theorem contractDart_pos_castSucc {n : ℕ} (e : Fin n) :
    contractDart (.pos e.castSucc) = some (.pos e) := by
  simp [contractDart]
@[simp]
theorem contractDart_neg_castSucc {n : ℕ} (e : Fin n) :
    contractDart (.neg e.castSucc) = some (.neg e) := by
  simp [contractDart]
def expandWord {n : ℕ} (a : Fin n) (word : SignedWord n) :
    SignedWord (n + 1) :=
  word.flatMap (expandDart a)
def contractWord {n : ℕ} (word : SignedWord (n + 1)) :
    SignedWord n :=
  word.filterMap contractDart
@[simp]
theorem expandWord_nil {n : ℕ} (a : Fin n) :
    expandWord a [] = [] :=
  rfl
@[simp]
theorem expandWord_cons {n : ℕ} (a : Fin n) (d : SignedDart (Fin n))
    (word : SignedWord n) :
    expandWord a (d :: word) = expandDart a d ++ expandWord a word :=
  rfl
@[simp]
theorem expandWord_append {n : ℕ} (a : Fin n)
    (left right : SignedWord n) :
    expandWord a (left ++ right) = expandWord a left ++ expandWord a right := by
  simp [expandWord]
@[simp]
theorem contractWord_nil {n : ℕ} :
    contractWord ([] : SignedWord (n + 1)) = [] :=
  rfl
@[simp]
theorem contractWord_append {n : ℕ}
    (left right : SignedWord (n + 1)) :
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
    (word : SignedWord n) :
    contractWord (expandWord a word) = word := by
  induction word with
  | nil => rfl
  | cons d word ih =>
      rw [expandWord_cons, contractWord_append, contractWord_expandDart, ih]
      rfl
@[simp]
theorem expandWord_eq_nil_iff {n : ℕ} (a : Fin n)
    (word : SignedWord n) :
    expandWord a word = [] ↔ word = [] := by
  constructor
  · intro h
    have hcontract := congrArg contractWord h
    simpa only [contractWord_expandWord, contractWord_nil] using hcontract
  · rintro rfl
    rfl
theorem expandWord_isRotated {n : ℕ} {a : Fin n}
    {left right : SignedWord n}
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
    {left right : SignedWord (n + 1)}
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
    (left right : SignedWord n) :
    (expandWord a left).IsRotated (expandWord a right) ↔
      left.IsRotated right := by
  constructor
  · intro h
    simpa only [contractWord_expandWord] using contractWord_isRotated h
  · exact expandWord_isRotated
theorem count_expandWord_castSucc {n : ℕ} (a e : Fin n)
    (word : SignedWord n) :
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
    (word : SignedWord n) :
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
theorem faceEquiv_apply_val (P : FiniteCyclicPresentation) (a : P.Edge)
    (f : P.Face) :
    (faceEquiv P a f).val = f.val :=
  rfl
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
def canonical {P : FiniteCyclicPresentation} (face : P.OrientedFace)
    (position : Fin ((P.orientedBoundary face).length + 1)) : P2Cut P where
  face := face
  left := (P.orientedBoundary face).take position
  right := (P.orientedBoundary face).drop position
  boundary_rotated := by
    simpa only [List.take_append_drop] using
      List.IsRotated.refl (P.orientedBoundary face)
end P2Cut
namespace P2
def freshEdge (P : FiniteCyclicPresentation) : Fin (P.edgeCount + 1) :=
  P1.freshEdge P.edgeCount
def retainWord {n : ℕ} (word : SignedWord n) :
    SignedWord (n + 1) :=
  word.map P1.castSuccDart
def storedWord {α : Type*} (orientation : Bool)
    (word : List (SignedDart α)) : List (SignedDart α) :=
  if orientation then inverseWord word else word
@[simp]
theorem retainWord_nil {n : ℕ} :
    retainWord ([] : SignedWord n) = [] :=
  rfl
@[simp]
theorem retainWord_append {n : ℕ}
    (left right : SignedWord n) :
    retainWord (left ++ right) = retainWord left ++ retainWord right := by
  simp [retainWord]
@[simp]
theorem castSuccDart_flip {n : ℕ} (d : SignedDart (Fin n)) :
    P1.castSuccDart d.flip = (P1.castSuccDart d).flip := by
  cases d <;> rfl
@[simp]
theorem retainWord_inverseWord {n : ℕ}
    (word : SignedWord n) :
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
    (word : SignedWord n) :
    P1.contractWord (retainWord word) = word := by
  induction word with
  | nil => rfl
  | cons d word ih =>
      rw [retainWord, List.map_cons]
      rw [P1.contractWord]
      simp only [List.filterMap_cons, contractDart_castSuccDart]
      exact congrArg (List.cons d) ih
def selectedOrientedBoundary (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    SignedWord (P.edgeCount + 1) :=
  retainWord cut.left ++ [.pos (freshEdge P)]
def rightOrientedBoundary (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    SignedWord (P.edgeCount + 1) :=
  .neg (freshEdge P) :: retainWord cut.right
def selectedBoundary (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    SignedWord (P.edgeCount + 1) :=
  storedWord cut.face.orientation (selectedOrientedBoundary P cut)
def rightBoundary (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    SignedWord (P.edgeCount + 1) :=
  storedWord cut.face.orientation (rightOrientedBoundary P cut)
def faceWord (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    Fin (P.faces.length + 1) → SignedWord (P.edgeCount + 1) :=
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
theorem split_edgeCount (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    (split P cut).edgeCount = P.edgeCount + 1 :=
  rfl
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
@[simp]
theorem faceEquiv_apply_val (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (f : Fin (P.faces.length + 1)) :
    (faceEquiv P cut f).val = f.val :=
  rfl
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
    (word : SignedWord n) :
    retainWord word = [] ↔ word = [] := by
  exact List.map_eq_nil_iff
theorem count_retainWord_castSucc {n : ℕ} (e : Fin n)
    (word : SignedWord n) :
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
    (left right : SignedWord n) :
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
theorem p1 {P Q : FiniteCyclicPresentation}
    (h : P1Subdivision P Q) :
    SubdivisionStep P Q :=
  Or.inr (Or.inl h)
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
theorem p1 {P Q : FiniteCyclicPresentation}
    (h : P1Subdivision P Q) : Subdivides P Q :=
  single (SubdivisionStep.p1 h)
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
abbrev oneFace {n : ℕ} (word : SignedWord n) :
    FiniteCyclicPresentation where
  edgeCount := n
  faces := [word]
theorem oneFace_boundary_zero {n : ℕ} (word : SignedWord n) :
    (oneFace word).boundary 0 = word :=
  rfl
abbrev source {n : ℕ} (a : Fin n)
    (U V X : SignedWord n) :
    FiniteCyclicPresentation :=
  oneFace (([.pos a] ++ U) ++ (V ++ [.neg a] ++ X))
abbrev target {n : ℕ} (a : Fin n)
    (U V X : SignedWord n) :
    FiniteCyclicPresentation :=
  oneFace ((U ++ [.neg a]) ++ (X ++ [.pos a] ++ V))
def sourceCut {n : ℕ} (a : Fin n)
    (U V X : SignedWord n) :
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
    (U V X : SignedWord n) :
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
    (U V X : SignedWord n) :
    (sourceCut a U V X).IsNondegenerate := by
  constructor <;> simp [sourceCut]
theorem targetCut_isNondegenerate {n : ℕ} (a : Fin n)
    (U V X : SignedWord n) :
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
    (word : SignedWord n)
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
    (U V X : SignedWord n) :
    (P2.split (target a U V X) (targetCut a U V X)).Face ≃
      (P2.split (source a U V X) (sourceCut a U V X)).Face :=
  (P2.faceEquiv (target a U V X) (targetCut a U V X)).symm.trans
    (P2.faceEquiv (source a U V X) (sourceCut a U V X))
@[simp]
theorem commonFaceEquiv_selected {n : ℕ} (a : Fin n)
    (U V X : SignedWord n) :
    commonFaceEquiv a U V X
        (P2.oldFace (target a U V X) (targetCut a U V X) 0) =
      P2.oldFace (source a U V X) (sourceCut a U V X) 0 :=
  rfl
theorem commonFaceEquiv_right {n : ℕ} (a : Fin n)
    (U V X : SignedWord n) :
    commonFaceEquiv a U V X
        (P2.rightFace (target a U V X) (targetCut a U V X)) =
      P2.rightFace (source a U V X) (sourceCut a U V X) :=
  rfl
theorem split_target_boundary_selected {n : ℕ} (a : Fin n)
    (U V X : SignedWord n) :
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
    (U V X : SignedWord n) :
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
    (U V X : SignedWord n) :
    (P2.split (target a U V X) (targetCut a U V X)).boundary
        (P2.rightFace (target a U V X) (targetCut a U V X)) =
      P2.rightBoundary (target a U V X) (targetCut a U V X) :=
  P2.split_boundary_right (target a U V X) (targetCut a U V X)
theorem split_source_boundary_right {n : ℕ} (a : Fin n)
    (U V X : SignedWord n) :
    (P2.split (source a U V X) (sourceCut a U V X)).boundary
        (P2.rightFace (source a U V X) (sourceCut a U V X)) =
      P2.rightBoundary (source a U V X) (sourceCut a U V X) :=
  P2.split_boundary_right (source a U V X) (sourceCut a U V X)
theorem map_selectedBoundary_isRotated {n : ℕ} (a : Fin n)
    (U V X : SignedWord n)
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
    (U V X : SignedWord n)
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
    (U V X : SignedWord n)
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
    (U V X : SignedWord n)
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
    (X Y : SignedWord n) :
    FiniteCyclicPresentation :=
  Dyck.oneFace (([.pos a] ++ X) ++ ([.pos a] ++ Y))
abbrev target {n : ℕ} (a : Fin n)
    (X Y : SignedWord n) :
    FiniteCyclicPresentation :=
  Dyck.oneFace ((X ++ [.pos a]) ++ ([.pos a] ++ inverseWord Y))
def sourceCut {n : ℕ} (a : Fin n)
    (X Y : SignedWord n) :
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
    (X Y : SignedWord n) :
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
    (X Y : SignedWord n) :
    (sourceCut a X Y).IsNondegenerate := by
  constructor <;> simp [sourceCut]
theorem targetCut_isNondegenerate {n : ℕ} (a : Fin n)
    (X Y : SignedWord n) :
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
    (word : SignedWord n)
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
    (X Y : SignedWord n) :
    (P2.split (target a X Y) (targetCut a X Y)).Face ≃
      (P2.split (source a X Y) (sourceCut a X Y)).Face :=
  (P2.faceEquiv (target a X Y) (targetCut a X Y)).symm.trans
    (P2.faceEquiv (source a X Y) (sourceCut a X Y))
@[simp]
theorem commonFaceEquiv_selected {n : ℕ} (a : Fin n)
    (X Y : SignedWord n) :
    commonFaceEquiv a X Y
        (P2.oldFace (target a X Y) (targetCut a X Y) 0) =
      P2.oldFace (source a X Y) (sourceCut a X Y) 0 :=
  rfl
@[simp]
theorem commonFaceEquiv_right {n : ℕ} (a : Fin n)
    (X Y : SignedWord n) :
    commonFaceEquiv a X Y
        (P2.rightFace (target a X Y) (targetCut a X Y)) =
      P2.rightFace (source a X Y) (sourceCut a X Y) :=
  rfl
def reverseCommonFace {n : ℕ} (a : Fin n)
    (X Y : SignedWord n)
    (q : (P2.split (target a X Y) (targetCut a X Y)).Face) : Bool :=
  decide (q = P2.rightFace (target a X Y) (targetCut a X Y))
@[simp]
theorem reverseCommonFace_selected {n : ℕ} (a : Fin n)
    (X Y : SignedWord n) :
    reverseCommonFace a X Y
        (P2.oldFace (target a X Y) (targetCut a X Y) 0) = false := by
  simp [reverseCommonFace, P2.oldFace, P2.rightFace, P2.faceEquiv,
    target, Dyck.oneFace] <;> rfl
theorem reverseCommonFace_right {n : ℕ} (a : Fin n)
    (X Y : SignedWord n) :
    reverseCommonFace a X Y
        (P2.rightFace (target a X Y) (targetCut a X Y)) = true := by
  simp [reverseCommonFace]
theorem split_target_boundary_selected {n : ℕ} (a : Fin n)
    (X Y : SignedWord n) :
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
    (X Y : SignedWord n) :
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
    (X Y : SignedWord n) :
    (P2.split (target a X Y) (targetCut a X Y)).boundary
        (P2.rightFace (target a X Y) (targetCut a X Y)) =
      P2.rightBoundary (target a X Y) (targetCut a X Y) :=
  P2.split_boundary_right (target a X Y) (targetCut a X Y)
theorem split_source_boundary_right {n : ℕ} (a : Fin n)
    (X Y : SignedWord n) :
    (P2.split (source a X Y) (sourceCut a X Y)).boundary
        (P2.rightFace (source a X Y) (sourceCut a X Y)) =
      P2.rightBoundary (source a X Y) (sourceCut a X Y) :=
  P2.split_boundary_right (source a X Y) (sourceCut a X Y)
theorem map_selectedBoundary_isRotated {n : ℕ} (a : Fin n)
    (X Y : SignedWord n)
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
    (X Y : SignedWord n)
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
    (X Y : SignedWord n)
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
theorem ofOneSidedP2 {P : ValidPresentation}
    (cut : P2Cut P.presentation)
    (honeSided :
      (cut.left = [] ∧ 0 < cut.right.length) ∨
        (0 < cut.left.length ∧ cut.right = [])) :
    NormalizationStep P
      ⟨P2.split P.presentation cut,
        P2.split_isSurfaceValid P.presentation cut P.valid⟩ :=
  .oneSidedP2 cut honeSided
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
theorem ofP1 {P Q : ValidPresentation}
    (h : P1Subdivision P.presentation Q.presentation) :
    NormalizationEquivalent P Q :=
  ofSubdivides (Subdivides.p1 h)
theorem ofP2 {P Q : ValidPresentation}
    (h : P2Subdivision P.presentation Q.presentation) :
    NormalizationEquivalent P Q :=
  ofSubdivides (Subdivides.p2 h)
theorem ofUnorientedIsoSymm {P Q : ValidPresentation}
    (e : UnorientedPresentationIso Q.presentation P.presentation) :
    NormalizationEquivalent P Q :=
  ofStep (.ofUnorientedIsoSymm e)
theorem ofOneSidedP2 {P : ValidPresentation}
    (cut : P2Cut P.presentation)
    (honeSided :
      (cut.left = [] ∧ 0 < cut.right.length) ∨
        (0 < cut.left.length ∧ cut.right = [])) :
    NormalizationEquivalent P
      ⟨P2.split P.presentation cut,
        P2.split_isSurfaceValid P.presentation cut P.valid⟩ :=
  ofStep (.ofOneSidedP2 cut honeSided)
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
theorem contractionNormalizationEquivalent
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validP : P.IsSurfaceValid) :
    NormalizationEquivalent
      ⟨expand P a, expand_isSurfaceValid P a validP⟩
      ⟨P, validP⟩ :=
  (NormalizationEquivalent.ofP1
    (P := ⟨P, validP⟩)
    (Q := ⟨expand P a, expand_isSurfaceValid P a validP⟩)
    (P1Subdivision.canonical P a)).symm
end P1
namespace P2
theorem oneSidedMergeNormalizationEquivalent
    (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (honeSided :
      (cut.left = [] ∧ 0 < cut.right.length) ∨
        (0 < cut.left.length ∧ cut.right = []))
    (validP : P.IsSurfaceValid) :
    NormalizationEquivalent
      ⟨split P cut, split_isSurfaceValid P cut validP⟩
      ⟨P, validP⟩ :=
  (NormalizationEquivalent.ofOneSidedP2
    (P := ⟨P, validP⟩) cut honeSided).symm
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
theorem oneFace_face_eq_zero {n : ℕ}
    (word : SignedWord n) (f : (oneFace word).Face) :
    f = 0 := by
  change (show Fin 1 from f) = (0 : Fin 1)
  exact Fin.eq_zero _
@[simp]
theorem oneFace_boundary {n : ℕ}
    (word : SignedWord n) (f : (oneFace word).Face) :
    (oneFace word).boundary f = word := by
  rw [oneFace_face_eq_zero word f]
  rfl
@[simp]
theorem oneFace_edgeMultiplicity {n : ℕ}
    (word : SignedWord n) (e : Fin n) :
    (oneFace word).edgeMultiplicity e =
      (word.map edgeOfDart).count e := by
  classical
  simp [edgeMultiplicity, faceEdgeMultiplicity, oneFace]
theorem oneFace_isSurfaceValid_of_edgePerm {n : ℕ}
    {sourceWord targetWord : SignedWord n}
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
    {sourceWord targetWord : SignedWord n}
    (hrotated : sourceWord.IsRotated targetWord) :
    SignedPresentationIso (oneFace sourceWord) (oneFace targetWord) where
  edgeRelabeling := EdgeRelabeling.refl _
  faceEquiv := Equiv.refl _
  boundary_rotated := by
    intro f
    rw [EdgeRelabeling.map_mapDart_refl,
      oneFace_boundary, oneFace_boundary]
    exact hrotated
theorem target_isSurfaceValid {n : ℕ} (a : Fin n)
    (U V X : SignedWord n)
    (validSource : (source a U V X).IsSurfaceValid) :
    (target a U V X).IsSurfaceValid := by
  apply oneFace_isSurfaceValid_of_edgePerm ?_ validSource
  rw [List.perm_iff_count]
  intro e
  simp only [List.map_append, List.map_singleton, edgeOfDart,
    List.count_append, List.count_cons, List.count_nil]
  omega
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
    (word : SignedWord n)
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
    (U V X : SignedWord n) :
    FiniteCyclicPresentation :=
  oneFace (([.neg a] ++ U) ++ (V ++ [.pos a] ++ X))
abbrev negativeTarget {n : ℕ} (a : Fin n)
    (U V X : SignedWord n) :
    FiniteCyclicPresentation :=
  oneFace ((U ++ [.pos a]) ++ (X ++ [.neg a] ++ V))
def negativeSourceSignedIso {n : ℕ} (a : Fin n)
    (U V X : SignedWord n)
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
    (U V X : SignedWord n)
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
theorem negativeTarget_isSurfaceValid {n : ℕ} (a : Fin n)
    (U V X : SignedWord n)
    (validSource : (negativeSource a U V X).IsSurfaceValid) :
    (negativeTarget a U V X).IsSurfaceValid := by
  apply oneFace_isSurfaceValid_of_edgePerm ?_ validSource
  rw [List.perm_iff_count]
  intro e
  simp only [List.map_append, List.map_singleton, edgeOfDart,
    List.count_append, List.count_cons, List.count_nil]
  omega
theorem negativeNormalizationEquivalent {n : ℕ} (a : Fin n)
    (U V X : SignedWord n)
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
    (X Y : SignedWord n)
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
    (X Y : SignedWord n) :
    FiniteCyclicPresentation :=
  Dyck.oneFace (([.neg a] ++ X) ++ ([.neg a] ++ Y))
abbrev negativeTarget {n : ℕ} (a : Fin n)
    (X Y : SignedWord n) :
    FiniteCyclicPresentation :=
  Dyck.oneFace ((X ++ [.neg a]) ++ ([.neg a] ++ inverseWord Y))
theorem negativeTarget_isSurfaceValid {n : ℕ} (a : Fin n)
    (X Y : SignedWord n)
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
    (X Y : SignedWord n)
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
    (X Y : SignedWord n)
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
    (X Y : SignedWord n)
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
    (X Y : SignedWord n) :
    FiniteCyclicPresentation :=
  Dyck.oneFace ([.pos a, .pos a] ++ X ++ Y)
abbrev adjacentTarget {n : ℕ} (a : Fin n)
    (X Y : SignedWord n) :
    FiniteCyclicPresentation :=
  source a Y (inverseWord X)
theorem adjacentTarget_isSurfaceValid {n : ℕ} (a : Fin n)
    (X Y : SignedWord n)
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
    (X Y : SignedWord n) :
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
    (X Y : SignedWord n)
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
abbrev source {n : ℕ} (a b : Fin n)
    (U V X Y : SignedWord n) :
    FiniteCyclicPresentation :=
  Dyck.source a U ([.pos b] ++ V) (X ++ [.neg b] ++ Y)
abbrev afterFirst {n : ℕ} (a b : Fin n)
    (U V X Y : SignedWord n) :
    FiniteCyclicPresentation :=
  Dyck.target a U ([.pos b] ++ V) (X ++ [.neg b] ++ Y)
abbrev secondSource {n : ℕ} (a b : Fin n)
    (U V X Y : SignedWord n) :
    FiniteCyclicPresentation :=
  Dyck.source b (V ++ U) ([.neg a] ++ X) (Y ++ [.pos a])
abbrev afterSecond {n : ℕ} (a b : Fin n)
    (U V X Y : SignedWord n) :
    FiniteCyclicPresentation :=
  Dyck.target b (V ++ U) ([.neg a] ++ X) (Y ++ [.pos a])
abbrev thirdSource {n : ℕ} (a b : Fin n)
    (U V X Y : SignedWord n) :
    FiniteCyclicPresentation :=
  Dyck.negativeSource a (X ++ V ++ U) ([.neg b] ++ Y) [.pos b]
abbrev target {n : ℕ} (a b : Fin n)
    (U V X Y : SignedWord n) :
    FiniteCyclicPresentation :=
  Dyck.negativeTarget a (X ++ V ++ U) ([.neg b] ++ Y) [.pos b]
theorem target_isSurfaceValid {n : ℕ} (a b : Fin n)
    (U V X Y : SignedWord n)
    (validSource : (source a b U V X Y).IsSurfaceValid) :
    (target a b U V X Y).IsSurfaceValid := by
  apply Dyck.oneFace_isSurfaceValid_of_edgePerm ?_ validSource
  rw [List.perm_iff_count]
  intro e
  simp only [List.map_append, List.map_cons, List.map_nil, edgeOfDart,
    List.count_append, List.count_cons, List.count_nil]
  omega
theorem target_boundary_isRotated_handle {n : ℕ} (a b : Fin n)
    (U V X Y : SignedWord n) :
    (target a b U V X Y).boundary 0 |>.IsRotated
      ([.pos a, .pos b, .neg a, .neg b] ++ Y ++ X ++ V ++ U) := by
  simp only [target, Dyck.negativeTarget, Dyck.oneFace_boundary_zero]
  convert
    (List.isRotated_append
      (l := X ++ V ++ U)
      (l' := [SignedDart.pos a, SignedDart.pos b,
        SignedDart.neg a, SignedDart.neg b] ++ Y)) using 1 <;>
    simp only [List.nil_append, List.cons_append, List.append_assoc]
theorem afterFirst_isRotated_secondSource {n : ℕ} (a b : Fin n)
    (U V X Y : SignedWord n) :
    (afterFirst a b U V X Y).boundary 0 |>.IsRotated
      ((secondSource a b U V X Y).boundary 0) := by
  simp only [afterFirst, secondSource, Dyck.target, Dyck.source,
    Dyck.oneFace_boundary_zero]
  convert
    (List.isRotated_append
      (l := U ++ [SignedDart.neg a] ++ X ++
        [SignedDart.neg b] ++ Y ++ [SignedDart.pos a])
      (l' := [SignedDart.pos b] ++ V)) using 1 <;>
    simp only [List.cons_append, List.append_assoc]
theorem afterSecond_isRotated_thirdSource {n : ℕ} (a b : Fin n)
    (U V X Y : SignedWord n) :
    (afterSecond a b U V X Y).boundary 0 |>.IsRotated
      ((thirdSource a b U V X Y).boundary 0) := by
  simp only [afterSecond, thirdSource, Dyck.target, Dyck.negativeSource,
    Dyck.oneFace_boundary_zero]
  convert
    (List.isRotated_append
      (l := V ++ U ++ [SignedDart.neg b] ++ Y ++
        [SignedDart.pos a] ++ [SignedDart.pos b])
      (l' := [SignedDart.neg a] ++ X)) using 1 <;>
    simp only [List.cons_append, List.append_assoc]
theorem normalizationEquivalent {n : ℕ} (a b : Fin n)
    (U V X Y : SignedWord n)
    (hab : a ≠ b)
    (haU : a ∉ U.map edgeOfDart)
    (haV : a ∉ V.map edgeOfDart)
    (haX : a ∉ X.map edgeOfDart)
    (haY : a ∉ Y.map edgeOfDart)
    (hbU : b ∉ U.map edgeOfDart)
    (hbV : b ∉ V.map edgeOfDart)
    (hbX : b ∉ X.map edgeOfDart)
    (hbY : b ∉ Y.map edgeOfDart)
    (validSource : (source a b U V X Y).IsSurfaceValid)
    (validTarget : (target a b U V X Y).IsSurfaceValid) :
    NormalizationEquivalent
      ⟨source a b U V X Y, validSource⟩
      ⟨target a b U V X Y, validTarget⟩ := by
  have haBV :
      a ∉ ([SignedDart.pos b] ++ V).map edgeOfDart := by
    simp [edgeOfDart, hab, haV]
  have haXbY :
      a ∉ (X ++ [SignedDart.neg b] ++ Y).map edgeOfDart := by
    simp [edgeOfDart, haX, hab, haY]
  let validAfterFirst : (afterFirst a b U V X Y).IsSurfaceValid :=
    Dyck.target_isSurfaceValid a U ([SignedDart.pos b] ++ V)
      (X ++ [SignedDart.neg b] ++ Y) validSource
  have hFirst :
      NormalizationEquivalent
        ⟨source a b U V X Y, validSource⟩
        ⟨afterFirst a b U V X Y, validAfterFirst⟩ :=
    Dyck.normalizationEquivalent a U ([SignedDart.pos b] ++ V)
      (X ++ [SignedDart.neg b] ++ Y) haU haBV haXbY
      validSource validAfterFirst
  let firstRotation :=
    Dyck.oneFaceSignedIsoOfIsRotated
      (afterFirst_isRotated_secondSource a b U V X Y)
  let validSecondSource : (secondSource a b U V X Y).IsSurfaceValid :=
    firstRotation.isSurfaceValid validAfterFirst
  have hRotateFirst :
      NormalizationEquivalent
        ⟨afterFirst a b U V X Y, validAfterFirst⟩
        ⟨secondSource a b U V X Y, validSecondSource⟩ :=
    NormalizationEquivalent.ofSignedIso firstRotation
  have hbVU : b ∉ (V ++ U).map edgeOfDart := by
    simp [hbV, hbU]
  have hbNegAX :
      b ∉ ([SignedDart.neg a] ++ X).map edgeOfDart := by
    simp [edgeOfDart, hab.symm, hbX]
  have hbYPosA :
      b ∉ (Y ++ [SignedDart.pos a]).map edgeOfDart := by
    simp [edgeOfDart, hbY, hab.symm]
  let validAfterSecond : (afterSecond a b U V X Y).IsSurfaceValid :=
    Dyck.target_isSurfaceValid b (V ++ U) ([SignedDart.neg a] ++ X)
      (Y ++ [SignedDart.pos a]) validSecondSource
  have hSecond :
      NormalizationEquivalent
        ⟨secondSource a b U V X Y, validSecondSource⟩
        ⟨afterSecond a b U V X Y, validAfterSecond⟩ :=
    Dyck.normalizationEquivalent b (V ++ U) ([SignedDart.neg a] ++ X)
      (Y ++ [SignedDart.pos a]) hbVU hbNegAX hbYPosA
      validSecondSource validAfterSecond
  let secondRotation :=
    Dyck.oneFaceSignedIsoOfIsRotated
      (afterSecond_isRotated_thirdSource a b U V X Y)
  let validThirdSource : (thirdSource a b U V X Y).IsSurfaceValid :=
    secondRotation.isSurfaceValid validAfterSecond
  have hRotateSecond :
      NormalizationEquivalent
        ⟨afterSecond a b U V X Y, validAfterSecond⟩
        ⟨thirdSource a b U V X Y, validThirdSource⟩ :=
    NormalizationEquivalent.ofSignedIso secondRotation
  have haXVU : a ∉ (X ++ V ++ U).map edgeOfDart := by
    simp [haX, haV, haU]
  have haNegBY :
      a ∉ ([SignedDart.neg b] ++ Y).map edgeOfDart := by
    simp [edgeOfDart, hab, haY]
  have haPosB :
      a ∉ ([SignedDart.pos b] : SignedWord n).map edgeOfDart := by
    simp [edgeOfDart, hab]
  have hThird :
      NormalizationEquivalent
        ⟨thirdSource a b U V X Y, validThirdSource⟩
        ⟨target a b U V X Y, validTarget⟩ :=
    Dyck.negativeNormalizationEquivalent a
      (X ++ V ++ U) ([SignedDart.neg b] ++ Y) [SignedDart.pos b]
      haXVU haNegBY haPosB validThirdSource validTarget
  exact hFirst.trans
    (hRotateFirst.trans
      (hSecond.trans (hRotateSecond.trans hThird)))
end Handle
namespace HandleToCrosscaps
end HandleToCrosscaps
namespace LoopGrouping
abbrev source {n : ℕ} (a : Fin n)
    (H X V : SignedWord n) :
    FiniteCyclicPresentation :=
  Dyck.oneFace (([.pos a] ++ H) ++ ([.neg a] ++ X ++ V))
abbrev rotatedSource {n : ℕ} (a : Fin n)
    (H X V : SignedWord n) :
    FiniteCyclicPresentation :=
  Dyck.negativeSource a X V H
abbrev target {n : ℕ} (a : Fin n)
    (H X V : SignedWord n) :
    FiniteCyclicPresentation :=
  Dyck.negativeTarget a X V H
theorem source_isRotated_rotatedSource {n : ℕ} (a : Fin n)
    (H X V : SignedWord n) :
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
    (H X V : SignedWord n) :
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
    (H X V : SignedWord n)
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

/- ClassificationOfSurfaces.FiniteCyclicCancellation -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
namespace FiniteCyclicPresentation
open SurfaceCellComplex
namespace Cancellation
abbrev target {n : ℕ} (X : SignedWord n) :
    FiniteCyclicPresentation :=
  Dyck.oneFace X
abbrev source {n : ℕ} (X : SignedWord n) :
    FiniteCyclicPresentation :=
  Dyck.oneFace
    ([.pos (P1.freshEdge n), .neg (P1.freshEdge n)] ++
      P2.retainWord X)
theorem retainWord_contractWord_of_fresh_not_mem {n : ℕ}
    (word : SignedWord (n + 1))
    (hfresh : P1.freshEdge n ∉ word.map edgeOfDart) :
    P2.retainWord (P1.contractWord word) = word := by
  induction word with
  | nil => rfl
  | cons d word ih =>
      have htail : P1.freshEdge n ∉ word.map edgeOfDart := by
        intro h
        exact hfresh (by simp [h])
      have hd : edgeOfDart d ≠ P1.freshEdge n := by
        intro h
        exact hfresh (by simp [h])
      cases d with
      | pos e =>
          induction e using Fin.lastCases with
          | last =>
              exact (hd rfl).elim
          | cast e =>
              rw [show P1.contractWord
                    (SignedDart.pos e.castSucc :: word) =
                  SignedDart.pos e :: P1.contractWord word by
                simp [P1.contractWord]]
              change
                P2.retainWord
                    (SignedDart.pos e :: P1.contractWord word) =
                  SignedDart.pos e.castSucc :: word
              have ih' := ih htail
              change
                (P1.contractWord word).map P1.castSuccDart = word at ih'
              rw [P2.retainWord, List.map_cons,
                P1.castSuccDart_pos, ih']
      | neg e =>
          induction e using Fin.lastCases with
          | last =>
              exact (hd rfl).elim
          | cast e =>
              rw [show P1.contractWord
                    (SignedDart.neg e.castSucc :: word) =
                  SignedDart.neg e :: P1.contractWord word by
                simp [P1.contractWord]]
              change
                P2.retainWord
                    (SignedDart.neg e :: P1.contractWord word) =
                  SignedDart.neg e.castSucc :: word
              have ih' := ih htail
              change
                (P1.contractWord word).map P1.castSuccDart = word at ih'
              rw [P2.retainWord, List.map_cons,
                P1.castSuccDart_neg, ih']
def moveToLast {n : ℕ} (a : Fin (n + 1)) :
    Fin (n + 1) ≃ Fin (n + 1) :=
  Equiv.swap a (Fin.last n)
def renamedTail {n : ℕ} (a : Fin (n + 1))
    (X : SignedWord (n + 1)) :
    SignedWord (n + 1) :=
  X.map (SignedDart.mapEquiv (moveToLast a))
def lowerTail {n : ℕ} (a : Fin (n + 1))
    (X : SignedWord (n + 1)) :
    SignedWord n :=
  P1.contractWord (renamedTail a X)
theorem freshEdge_not_mem_renamedTail {n : ℕ}
    (a : Fin (n + 1))
    (X : SignedWord (n + 1))
    (ha : a ∉ X.map edgeOfDart) :
    P1.freshEdge n ∉ (renamedTail a X).map edgeOfDart := by
  intro hfresh
  rcases List.mem_map.mp hfresh with ⟨d, hd, hedge⟩
  rcases List.mem_map.mp hd with ⟨old, hold, rfl⟩
  rw [edgeOfDart_mapEquiv] at hedge
  have holdEdge : edgeOfDart old = a := by
    apply (moveToLast a).injective
    rw [hedge]
    simp [moveToLast, P1.freshEdge]
  exact ha (List.mem_map.mpr ⟨old, hold, holdEdge⟩)
theorem retainWord_lowerTail {n : ℕ}
    (a : Fin (n + 1))
    (X : SignedWord (n + 1))
    (ha : a ∉ X.map edgeOfDart) :
    P2.retainWord (lowerTail a X) = renamedTail a X :=
  retainWord_contractWord_of_fresh_not_mem
    (renamedTail a X) (freshEdge_not_mem_renamedTail a X ha)
abbrev namedSource {n : ℕ} (a : Fin (n + 1))
    (X : SignedWord (n + 1)) :
    FiniteCyclicPresentation :=
  Dyck.oneFace ([.pos a, .neg a] ++ X)
def namedSourceSignedIso {n : ℕ}
    (a : Fin (n + 1))
    (X : SignedWord (n + 1))
    (ha : a ∉ X.map edgeOfDart) :
    SignedPresentationIso
      (namedSource a X) (source (lowerTail a X)) where
  edgeRelabeling := EdgeRelabeling.ofEquiv (moveToLast a)
  faceEquiv := Equiv.refl _
  boundary_rotated := by
    intro f
    rw [Dyck.oneFace_boundary, Dyck.oneFace_boundary]
    rw [EdgeRelabeling.map_mapDart_ofEquiv]
    rw [retainWord_lowerTail a X ha]
    change
      ([SignedDart.mapEquiv (moveToLast a) (.pos a),
          SignedDart.mapEquiv (moveToLast a) (.neg a)] ++
        renamedTail a X).IsRotated
        ([.pos (P1.freshEdge n), .neg (P1.freshEdge n)] ++
          renamedTail a X)
    have hmove : moveToLast a a = P1.freshEdge n := by
      simp [moveToLast, P1.freshEdge]
    rw [show SignedDart.mapEquiv (moveToLast a) (.pos a) =
          .pos (P1.freshEdge n) by simp [hmove],
      show SignedDart.mapEquiv (moveToLast a) (.neg a) =
          .neg (P1.freshEdge n) by simp [hmove]]
def sourceCut {n : ℕ} (X : SignedWord n) :
    P2Cut (source X) where
  face := ⟨0, false⟩
  left := [.pos (P1.freshEdge n)]
  right := [.neg (P1.freshEdge n)] ++ P2.retainWord X
  boundary_rotated := by
    exact List.IsRotated.refl _
def targetCut {n : ℕ} (X : SignedWord n) :
    P2Cut (target X) :=
  P2Cut.canonical ⟨0, false⟩ 0
@[simp]
theorem sourceCut_left {n : ℕ} (X : SignedWord n) :
    (sourceCut X).left = [.pos (P1.freshEdge n)] :=
  rfl
@[simp]
theorem sourceCut_right {n : ℕ} (X : SignedWord n) :
    (sourceCut X).right =
      [.neg (P1.freshEdge n)] ++ P2.retainWord X :=
  rfl
theorem sourceCut_isNondegenerate {n : ℕ}
    (X : SignedWord n) :
    (sourceCut X).IsNondegenerate := by
  constructor <;> simp
@[simp]
theorem targetCut_left {n : ℕ} (X : SignedWord n) :
    (targetCut X).left = [] :=
  rfl
theorem expandWord_retainWord_fresh {n : ℕ}
    (X : SignedWord n) :
    P1.expandWord (P1.freshEdge n) (P2.retainWord X) =
      P2.retainWord (P2.retainWord X) := by
  change
    P1.expandWord (Fin.last n) (X.map P1.castSuccDart) =
      (X.map P1.castSuccDart).map P1.castSuccDart
  induction X with
  | nil => rfl
  | cons d X ih =>
      simp only [List.map_cons, P1.expandWord_cons]
      cases d with
      | pos e =>
          simp only [P1.castSuccDart_pos]
          rw [P1.expandDart_pos_of_ne (Fin.castSucc_ne_last e)]
          simp only [ih, List.singleton_append]
      | neg e =>
          simp only [P1.castSuccDart_neg]
          rw [P1.expandDart_neg_of_ne (Fin.castSucc_ne_last e)]
          simp only [ih, List.singleton_append]
theorem split_source_eq_expand_split_target {n : ℕ}
    (X : SignedWord n) :
    P2.split (source X) (sourceCut X) =
      P1.expand (P2.split (target X) (targetCut X))
        (P2.freshEdge (target X)) := by
  simp only [P2.split, source, Dyck.oneFace, P1.freshEdge, P2.retainWord,
    List.cons_append, List.nil_append, List.length_cons, List.length_nil, zero_add,
    Nat.reduceAdd, List.ofFn_succ, P2.faceWord, P2.rightBoundary, P2.storedWord,
    sourceCut, Bool.false_eq_true, ↓reduceIte, P2.rightOrientedBoundary,
    P2.freshEdge, List.map_cons, P1.castSuccDart_neg, List.map_map,
    P2.selectedBoundary, P2.selectedOrientedBoundary, P1.castSuccDart_pos,
    List.map_nil, Dyck.oneFace_boundary, Fin.isValue, Fin.cast_eq_self,
    Fin.succ_zero_eq_one, List.ofFn_zero, P1.expand, target, targetCut,
    P2Cut.canonical, Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.take_zero,
    List.drop_zero, P1.expandWord, mk.injEq, heq_eq_eq,
    List.cons.injEq, and_true, true_and]
  constructor
  · change
      [SignedDart.pos (Fin.last n).castSucc,
        SignedDart.pos (Fin.last (n + 1))] =
        P1.expandWord (Fin.last n) [.pos (Fin.last n)]
    simp [P1.firstSubedge, P1.freshEdge]
  · change
      SignedDart.neg (Fin.last (n + 1)) ::
          SignedDart.neg (Fin.last n).castSucc ::
            X.map (P1.castSuccDart ∘ P1.castSuccDart) =
        P1.expandWord (Fin.last n)
          (SignedDart.neg (Fin.last n) ::
            X.map P1.castSuccDart)
    rw [P1.expandWord_cons, P1.expandDart_neg_self,
      show
        P1.expandWord (Fin.last n) (X.map P1.castSuccDart) =
          (X.map P1.castSuccDart).map P1.castSuccDart by
            simpa [P1.freshEdge, P2.retainWord] using
              expandWord_retainWord_fresh X]
    simp [P1.firstSubedge, P1.freshEdge, Function.comp_def]
theorem target_isSurfaceValid {n : ℕ}
    (X : SignedWord n)
    (hX : X ≠ [])
    (validSource : (source X).IsSurfaceValid) :
    (target X).IsSurfaceValid := by
  classical
  refine ⟨⟨0⟩, ?_, ?_, ?_⟩
  · intro f
    have hsourceNonempty :
        ([.pos (P1.freshEdge n), .neg (P1.freshEdge n)] ++
          P2.retainWord X) ≠ [] := by
      simp
    simpa [target, Dyck.oneFace_boundary] using hX
  · intro f g _h
    exact Dyck.oneFace_face_eq_zero X f |>.trans
      (Dyck.oneFace_face_eq_zero X g).symm
  · intro e
    have hmultiplicity := validSource.2.2.2 e.castSucc
    rw [Dyck.oneFace_edgeMultiplicity] at hmultiplicity ⊢
    simp only [List.map_append, List.map_cons,
      List.map_nil, edgeOfDart, List.count_append,
      List.count_cons, List.count_nil] at hmultiplicity
    rw [P2.count_retainWord_castSucc] at hmultiplicity
    have hne : e.castSucc ≠ P1.freshEdge n :=
      P1.firstSubedge_ne_freshEdge e
    simp only [beq_iff_eq, hne.symm, ↓reduceIte, add_zero, zero_add] at hmultiplicity
    exact hmultiplicity
theorem normalizationEquivalent {n : ℕ}
    (X : SignedWord n)
    (hX : X ≠ [])
    (validSource : (source X).IsSurfaceValid) :
    NormalizationEquivalent
      ⟨source X, validSource⟩
      ⟨target X, target_isSurfaceValid X hX validSource⟩ := by
  let validTarget : (target X).IsSurfaceValid :=
    target_isSurfaceValid X hX validSource
  let sourceSplit := P2.split (source X) (sourceCut X)
  let targetSplit := P2.split (target X) (targetCut X)
  let validSourceSplit : sourceSplit.IsSurfaceValid :=
    P2.split_isSurfaceValid (source X) (sourceCut X) validSource
  let validTargetSplit : targetSplit.IsSurfaceValid :=
    P2.split_isSurfaceValid (target X) (targetCut X) validTarget
  have hsource :
      NormalizationEquivalent
        ⟨source X, validSource⟩
        ⟨sourceSplit, validSourceSplit⟩ :=
    NormalizationEquivalent.ofP2
      (P2Subdivision.canonical
        (source X) (sourceCut X) (sourceCut_isNondegenerate X))
  have hmiddle :
      NormalizationEquivalent
        ⟨sourceSplit, validSourceSplit⟩
        ⟨targetSplit, validTargetSplit⟩ := by
    have hcontract :=
      P1.contractionNormalizationEquivalent
        targetSplit (P2.freshEdge (target X)) validTargetSplit
    have hnode :
        (⟨sourceSplit, validSourceSplit⟩ : ValidPresentation) =
          ⟨P1.expand targetSplit (P2.freshEdge (target X)),
            P1.expand_isSurfaceValid targetSplit
              (P2.freshEdge (target X)) validTargetSplit⟩ := by
      apply ValidPresentation.ext
      exact split_source_eq_expand_split_target X
    rw [hnode]
    exact hcontract
  have htarget :
      NormalizationEquivalent
        ⟨targetSplit, validTargetSplit⟩
        ⟨target X, validTarget⟩ := by
    apply P2.oneSidedMergeNormalizationEquivalent
    exact Or.inl
      ⟨targetCut_left X,
        List.length_pos_iff_ne_nil.mpr hX⟩
  exact hsource.trans (hmiddle.trans htarget)
namespace Context
end Context
theorem namedNormalizationEquivalent {n : ℕ}
    (a : Fin (n + 1))
    (X : SignedWord (n + 1))
    (ha : a ∉ X.map edgeOfDart)
    (hlower : lowerTail a X ≠ [])
    (validSource : (namedSource a X).IsSurfaceValid) :
    NormalizationEquivalent
      ⟨namedSource a X, validSource⟩
      ⟨target (lowerTail a X),
        target_isSurfaceValid (lowerTail a X) hlower
          ((namedSourceSignedIso a X ha).isSurfaceValid validSource)⟩ := by
  let sourceIso := namedSourceSignedIso a X ha
  let validBase : (source (lowerTail a X)).IsSurfaceValid :=
    sourceIso.isSurfaceValid validSource
  exact
    (NormalizationEquivalent.ofSignedIso sourceIso).trans
      (normalizationEquivalent (lowerTail a X) hlower validBase)
abbrev negativeNamedSource {n : ℕ} (a : Fin (n + 1))
    (X : SignedWord (n + 1)) :
    FiniteCyclicPresentation :=
  Dyck.oneFace ([.neg a, .pos a] ++ X)
def negativeNamedSourceSignedIso {n : ℕ}
    (a : Fin (n + 1))
    (X : SignedWord (n + 1))
    (ha : a ∉ X.map edgeOfDart) :
    SignedPresentationIso
      (negativeNamedSource a X) (namedSource a X) where
  edgeRelabeling := Dyck.reverseEdgeRelabeling a
  faceEquiv := Equiv.refl _
  boundary_rotated := by
    intro f
    rw [Dyck.oneFace_boundary, Dyck.oneFace_boundary]
    simp only [List.map_append, List.map_cons, List.map_nil,
      Dyck.reverseEdgeRelabeling_neg,
      Dyck.reverseEdgeRelabeling_pos]
    rw [Dyck.reverseEdgeRelabeling_word a X ha]
theorem negativeNamedNormalizationEquivalent {n : ℕ}
    (a : Fin (n + 1))
    (X : SignedWord (n + 1))
    (ha : a ∉ X.map edgeOfDart)
    (hlower : lowerTail a X ≠ [])
    (validSource : (negativeNamedSource a X).IsSurfaceValid) :
    NormalizationEquivalent
      ⟨negativeNamedSource a X, validSource⟩
      ⟨target (lowerTail a X),
        target_isSurfaceValid (lowerTail a X) hlower
          ((namedSourceSignedIso a X ha).isSurfaceValid
            ((negativeNamedSourceSignedIso a X ha).isSurfaceValid
              validSource))⟩ := by
  let signIso := negativeNamedSourceSignedIso a X ha
  let validPositive : (namedSource a X).IsSurfaceValid :=
    signIso.isSurfaceValid validSource
  exact
    (NormalizationEquivalent.ofSignedIso signIso).trans
      (namedNormalizationEquivalent a X ha hlower validPositive)
theorem normalizationEquivalentOfIsRotated {n : ℕ}
    (word : SignedWord (n + 1))
    (a : Fin (n + 1))
    (X : SignedWord (n + 1))
    (hrotated : word.IsRotated ([.pos a, .neg a] ++ X))
    (ha : a ∉ X.map edgeOfDart)
    (hlower : lowerTail a X ≠ [])
    (validSource : (Dyck.oneFace word).IsSurfaceValid) :
    NormalizationEquivalent
      ⟨Dyck.oneFace word, validSource⟩
      ⟨target (lowerTail a X),
        target_isSurfaceValid (lowerTail a X) hlower
          ((namedSourceSignedIso a X ha).isSurfaceValid
            ((Dyck.oneFaceSignedIsoOfIsRotated hrotated).isSurfaceValid
              validSource))⟩ := by
  let rotation := Dyck.oneFaceSignedIsoOfIsRotated hrotated
  let validNamed : (namedSource a X).IsSurfaceValid :=
    rotation.isSurfaceValid validSource
  exact
    (NormalizationEquivalent.ofSignedIso rotation).trans
      (namedNormalizationEquivalent a X ha hlower validNamed)
theorem negativeNormalizationEquivalentOfIsRotated {n : ℕ}
    (word : SignedWord (n + 1))
    (a : Fin (n + 1))
    (X : SignedWord (n + 1))
    (hrotated : word.IsRotated ([.neg a, .pos a] ++ X))
    (ha : a ∉ X.map edgeOfDart)
    (hlower : lowerTail a X ≠ [])
    (validSource : (Dyck.oneFace word).IsSurfaceValid) :
    NormalizationEquivalent
      ⟨Dyck.oneFace word, validSource⟩
      ⟨target (lowerTail a X),
        target_isSurfaceValid (lowerTail a X) hlower
          ((namedSourceSignedIso a X ha).isSurfaceValid
            ((negativeNamedSourceSignedIso a X ha).isSurfaceValid
              ((Dyck.oneFaceSignedIsoOfIsRotated hrotated).isSurfaceValid
                validSource)))⟩ := by
  let rotation := Dyck.oneFaceSignedIsoOfIsRotated hrotated
  let validNamed : (negativeNamedSource a X).IsSurfaceValid :=
    rotation.isSurfaceValid validSource
  exact
    (NormalizationEquivalent.ofSignedIso rotation).trans
      (negativeNamedNormalizationEquivalent
        a X ha hlower validNamed)
end Cancellation
end FiniteCyclicPresentation
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ClassificationOfSurfaces.FiniteCyclicReduction -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
namespace FiniteCyclicPresentation
open SurfaceCellComplex
namespace Reduction
theorem exists_dart_of_mem_map_edgeOfDart
    {α : Type*} {e : α} {word : List (SignedDart α)}
    (he : e ∈ word.map edgeOfDart) :
    ∃ d ∈ word, edgeOfDart d = e := by
  rcases List.mem_map.mp he with ⟨d, hd, hde⟩
  exact ⟨d, hd, hde⟩
end Reduction
end FiniteCyclicPresentation
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ClassificationOfSurfaces.FiniteCyclicWordReductionCore -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
namespace FiniteCyclicPresentation
open SurfaceCellComplex
namespace WordReduction
open Dyck (oneFace oneFace_boundary oneFace_boundary_zero oneFaceSignedIsoOfIsRotated oneFace_edgeMultiplicity oneFace_isSurfaceValid_of_edgePerm)
def inversePair {Edge : Type} (a : Edge) : Bool → List (SignedDart Edge)
  | false => [.pos a, .neg a]
  | true => [.neg a, .pos a]
structure CancellablePair {n : ℕ}
    (word : SignedWord n) where
  edge : Fin n
  tail : SignedWord n
  negativeFirst : Bool
  rotated : word.IsRotated (inversePair edge negativeFirst ++ tail)
def IsPairReduced {n : ℕ}
    (word : SignedWord n) : Prop :=
  IsEmpty (CancellablePair word)
theorem CancellablePair.edge_not_mem_tail {n : ℕ}
    {word : SignedWord n}
    (pair : CancellablePair word)
    (valid : (oneFace word).IsSurfaceValid) :
    pair.edge ∉ pair.tail.map edgeOfDart := by
  intro htail
  have hpositive :
      0 < (pair.tail.map edgeOfDart).count pair.edge :=
    List.count_pos_iff.mpr htail
  have hcount :=
    (pair.rotated.map edgeOfDart).perm.count_eq pair.edge
  have hmultiplicity := valid.2.2.2 pair.edge
  rw [oneFace_edgeMultiplicity] at hmultiplicity
  have hcount' :
      (word.map edgeOfDart).count pair.edge =
        2 + (pair.tail.map edgeOfDart).count pair.edge := by
    rw [hcount]
    cases pair.negativeFirst <;>
      simp [inversePair, edgeOfDart] <;>
      omega
  omega
namespace CancellationResult
end CancellationResult
namespace Pairing
def dart {α : Type*} (a : α) : Bool → SignedDart α
  | false => .pos a
  | true => .neg a
def dartNegative {α : Type*} : SignedDart α → Bool
  | .pos _ => false
  | .neg _ => true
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
theorem edgeOfDart_pos {α : Type*} (a : α) :
    edgeOfDart (.pos a) = a := rfl
@[simp]
theorem edgeOfDart_neg {α : Type*} (a : α) :
    edgeOfDart (.neg a) = a := rfl
@[simp]
theorem dart_edgeOfDart_dartNegative {α : Type*}
    (d : SignedDart α) :
    dart (edgeOfDart d) (dartNegative d) = d := by
  cases d <;> rfl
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
theorem isSurfaceValid_of_p1Expand
    (P : FiniteCyclicPresentation) (a : P.Edge)
    (validExpand : (P1.expand P a).IsSurfaceValid) :
    P.IsSurfaceValid := by
  refine
    ⟨(P1.faceEquiv P a).nonempty_congr.mpr
        validExpand.1,
      ?_, ?_, ?_⟩
  · intro face hboundary
    apply validExpand.2.1
      (P1.faceEquiv P a face)
    rw [P1.expand_boundary, hboundary]
    rfl
  · intro firstFace secondFace hrotated
    apply (P1.faceEquiv P a).injective
    apply validExpand.2.2.1
    rw [P1.expand_boundary, P1.expand_boundary]
    exact
      (P1.expandWord_isRotated_iff a
        (P.boundary firstFace)
        (P.boundary secondFace)).mpr hrotated
  · intro edge
    have hmultiplicity :=
      validExpand.2.2.2 edge.castSucc
    rw [← P1.edgeMultiplicity_expand_castSucc
      P a edge] at hmultiplicity
    exact hmultiplicity
theorem count_edgeOfDart_eq_pos_add_neg {n : ℕ}
    (word : SignedWord n) (a : Fin n) :
    (word.map edgeOfDart).count a =
      word.count (.pos a) + word.count (.neg a) := by
  induction word with
  | nil => simp
  | cons d word ih =>
      cases d with
      | pos e =>
          by_cases hea : e = a
          · subst e
            simp [edgeOfDart, ih]
            omega
          · simp [edgeOfDart, ih, hea]
      | neg e =>
          by_cases hea : e = a
          · subst e
            simp [edgeOfDart, ih]
            omega
          · simp [edgeOfDart, ih, hea]
inductive EdgePattern {n : ℕ}
    (word : SignedWord n) (a : Fin n)
  | boundary
      (total : (word.map edgeOfDart).count a = 1)
  | positiveCrosscap
      (positive : word.count (.pos a) = 2)
      (negative : word.count (.neg a) = 0)
  | negativeCrosscap
      (positive : word.count (.pos a) = 0)
      (negative : word.count (.neg a) = 2)
  | opposite
      (positive : word.count (.pos a) = 1)
      (negative : word.count (.neg a) = 1)
def HasValidUsedMultiplicities {n : ℕ}
    (word : SignedWord n) : Prop :=
  ∀ a, a ∈ word.map edgeOfDart →
    (word.map edgeOfDart).count a = 1 ∨
      (word.map edgeOfDart).count a = 2
namespace ResidualPairReductionTrace
end ResidualPairReductionTrace
namespace ResidualPairReduction
end ResidualPairReduction
theorem exists_edgePattern_of_multiplicity {n : ℕ}
    (word : SignedWord n) (a : Fin n)
    (hmultiplicity :
      (word.map edgeOfDart).count a = 1 ∨
        (word.map edgeOfDart).count a = 2) :
    Nonempty (EdgePattern word a) := by
  rcases hmultiplicity with hone | htwo
  · exact ⟨.boundary hone⟩
  · have hsum :
        word.count (.pos a) + word.count (.neg a) = 2 := by
      rw [← count_edgeOfDart_eq_pos_add_neg]
      exact htwo
    by_cases hpositive : word.count (.pos a) = 2
    · exact ⟨.positiveCrosscap hpositive (by omega)⟩
    · by_cases hnegative : word.count (.neg a) = 2
      · exact ⟨.negativeCrosscap (by omega) hnegative⟩
      · exact ⟨.opposite (by omega) (by omega)⟩
theorem exists_decomposition_of_count_eq_one {n : ℕ}
    (word : SignedWord n) (a : Fin n)
    (hcount : (word.map edgeOfDart).count a = 1) :
    ∃ (negative : Bool) (left right : SignedWord n),
      word = left ++ dart a negative :: right ∧
        a ∉ left.map edgeOfDart ∧
        a ∉ right.map edgeOfDart := by
  have hmem : a ∈ word.map edgeOfDart :=
    List.count_pos_iff.mp (by omega)
  rcases Reduction.exists_dart_of_mem_map_edgeOfDart hmem with
    ⟨d, hdword, hdedge⟩
  rw [List.mem_iff_append] at hdword
  rcases hdword with ⟨left, right, hword⟩
  have hleftCount : (left.map edgeOfDart).count a = 0 := by
    rw [hword] at hcount
    simp only [List.map_append, List.map_cons, List.count_append,
      List.count_cons] at hcount
    rw [hdedge] at hcount
    simp only [beq_self_eq_true, if_true] at hcount
    omega
  have hrightCount : (right.map edgeOfDart).count a = 0 := by
    rw [hword] at hcount
    simp only [List.map_append, List.map_cons, List.count_append,
      List.count_cons] at hcount
    rw [hdedge] at hcount
    simp only [beq_self_eq_true, if_true] at hcount
    omega
  have hleft : a ∉ left.map edgeOfDart :=
    List.count_eq_zero.mp hleftCount
  have hright : a ∉ right.map edgeOfDart :=
    List.count_eq_zero.mp hrightCount
  cases d with
  | pos e =>
      change e = a at hdedge
      subst e
      exact ⟨false, left, right, hword, hleft, hright⟩
  | neg e =>
      change e = a at hdedge
      subst e
      exact ⟨true, left, right, hword, hleft, hright⟩
structure DoubleOccurrenceForm {n : ℕ}
    (word : SignedWord n) (a : Fin n) where
  firstNegative : Bool
  secondNegative : Bool
  between : SignedWord n
  remainder : SignedWord n
  rotated :
    word.IsRotated
      (dart a firstNegative :: between ++
        dart a secondNegative :: remainder)
  edge_not_mem_between : a ∉ between.map edgeOfDart
  edge_not_mem_remainder : a ∉ remainder.map edgeOfDart
theorem exists_doubleOccurrenceForm_of_count_eq_two {n : ℕ}
    (word : SignedWord n) (a : Fin n)
    (hcount : (word.map edgeOfDart).count a = 2) :
    Nonempty (DoubleOccurrenceForm word a) := by
  have hmem : a ∈ word.map edgeOfDart :=
    List.count_pos_iff.mp (by omega)
  rcases Reduction.exists_dart_of_mem_map_edgeOfDart hmem with
    ⟨first, hfirstWord, hfirstEdge⟩
  rw [List.mem_iff_append] at hfirstWord
  rcases hfirstWord with ⟨left, right, hword⟩
  let cyclicRemainder := right ++ left
  have hcyclicCount :
      (cyclicRemainder.map edgeOfDart).count a = 1 := by
    rw [hword] at hcount
    simp only [List.map_append, List.map_cons, List.count_append,
      List.count_cons] at hcount
    rw [hfirstEdge] at hcount
    simp only [beq_self_eq_true, if_true] at hcount
    simp only [cyclicRemainder, List.map_append, List.count_append]
    omega
  rcases exists_decomposition_of_count_eq_one
      cyclicRemainder a hcyclicCount with
    ⟨secondNegative, between, remainder,
      hcyclic, hbetween, hremainder⟩
  have hrotation :
      word.IsRotated (first :: cyclicRemainder) := by
    rw [hword]
    simpa only [List.cons_append, List.append_assoc,
      cyclicRemainder] using
      (List.isRotated_append
        (l := left) (l' := first :: right))
  rw [hcyclic] at hrotation
  cases first with
  | pos e =>
      change e = a at hfirstEdge
      subst e
      exact ⟨
        { firstNegative := false
          secondNegative := secondNegative
          between := between
          remainder := remainder
          rotated := by
            simpa [dart, List.cons_append,
              List.append_assoc] using hrotation
          edge_not_mem_between := hbetween
          edge_not_mem_remainder := hremainder }⟩
  | neg e =>
      change e = a at hfirstEdge
      subst e
      exact ⟨
        { firstNegative := true
          secondNegative := secondNegative
          between := between
          remainder := remainder
          rotated := by
            simpa [dart, List.cons_append,
              List.append_assoc] using hrotation
          edge_not_mem_between := hbetween
          edge_not_mem_remainder := hremainder }⟩
structure CrosscapOccurrenceForm {n : ℕ}
    (word : SignedWord n) (a : Fin n) where
  negative : Bool
  between : SignedWord n
  remainder : SignedWord n
  rotated :
    word.IsRotated
      (dart a negative :: between ++
        dart a negative :: remainder)
  edge_not_mem_between : a ∉ between.map edgeOfDart
  edge_not_mem_remainder : a ∉ remainder.map edgeOfDart
structure OppositeOccurrenceForm {n : ℕ}
    (word : SignedWord n) (a : Fin n) where
  between : SignedWord n
  remainder : SignedWord n
  rotated :
    word.IsRotated
      (.pos a :: between ++ .neg a :: remainder)
  edge_not_mem_between : a ∉ between.map edgeOfDart
  edge_not_mem_remainder : a ∉ remainder.map edgeOfDart
structure OppositeArcForm {n : ℕ}
    (word : SignedWord n) (a : Fin n) where
  firstNegative : Bool
  between : SignedWord n
  remainder : SignedWord n
  rotated :
    word.IsRotated
      (dart a firstNegative :: between ++
        dart a (!firstNegative) :: remainder)
  edge_not_mem_between : a ∉ between.map edgeOfDart
  edge_not_mem_remainder : a ∉ remainder.map edgeOfDart
def OppositeOccurrenceForm.toArc {n : ℕ}
    {word : SignedWord n} {a : Fin n}
    (form : OppositeOccurrenceForm word a) :
    OppositeArcForm word a where
  firstNegative := false
  between := form.between
  remainder := form.remainder
  rotated := by
    simpa [dart] using form.rotated
  edge_not_mem_between := form.edge_not_mem_between
  edge_not_mem_remainder := form.edge_not_mem_remainder
theorem OppositeArcForm.between_ne_nil {n : ℕ}
    {word : SignedWord n} {a : Fin n}
    (form : OppositeArcForm word a)
    (reduced : IsPairReduced word) :
    form.between ≠ [] := by
  intro hbetween
  rcases reduced with ⟨hreduced⟩
  apply hreduced
  cases horientation : form.firstNegative
  · exact
      { edge := a
        tail := form.remainder
        negativeFirst := false
        rotated := by
          simpa [inversePair, dart, horientation,
            hbetween] using form.rotated }
  · exact
      { edge := a
        tail := form.remainder
        negativeFirst := true
        rotated := by
          simpa [inversePair, dart, horientation,
            hbetween] using form.rotated }
structure InterleavedOccurrenceForm {n : ℕ}
    (word : SignedWord n) (a b : Fin n) where
  bNegativeInside : Bool
  beforeB : SignedWord n
  beforeNegA : SignedWord n
  beforeOutsideB : SignedWord n
  remainder : SignedWord n
  rotated :
    word.IsRotated
      (.pos a :: beforeB ++
        dart b bNegativeInside :: beforeNegA ++
        .neg a :: beforeOutsideB ++
        dart b (!bNegativeInside) :: remainder)
  edge_ne : a ≠ b
  a_not_mem_beforeB : a ∉ beforeB.map edgeOfDart
  a_not_mem_beforeNegA : a ∉ beforeNegA.map edgeOfDart
  a_not_mem_beforeOutsideB : a ∉ beforeOutsideB.map edgeOfDart
  a_not_mem_remainder : a ∉ remainder.map edgeOfDart
  b_not_mem_beforeB : b ∉ beforeB.map edgeOfDart
  b_not_mem_beforeNegA : b ∉ beforeNegA.map edgeOfDart
  b_not_mem_beforeOutsideB : b ∉ beforeOutsideB.map edgeOfDart
  b_not_mem_remainder : b ∉ remainder.map edgeOfDart
theorem exists_positiveCrosscapOccurrenceForm {n : ℕ}
    (word : SignedWord n) (a : Fin n)
    (hpositive : word.count (.pos a) = 2)
    (hnegative : word.count (.neg a) = 0) :
    Nonempty (CrosscapOccurrenceForm word a) := by
  have htotal : (word.map edgeOfDart).count a = 2 := by
    rw [count_edgeOfDart_eq_pos_add_neg, hpositive, hnegative]
  rcases exists_doubleOccurrenceForm_of_count_eq_two
      word a htotal with ⟨form⟩
  have hcount :=
    form.rotated.perm.count_eq (.neg a)
  rw [hnegative] at hcount
  cases hfirst : form.firstNegative <;>
    cases hsecond : form.secondNegative
  · exact ⟨
      { negative := false
        between := form.between
        remainder := form.remainder
        rotated := by
          simpa [dart, hfirst, hsecond] using form.rotated
        edge_not_mem_between := form.edge_not_mem_between
        edge_not_mem_remainder := form.edge_not_mem_remainder }⟩
  all_goals
    simp [dart, hfirst, hsecond] at hcount
theorem exists_negativeCrosscapOccurrenceForm {n : ℕ}
    (word : SignedWord n) (a : Fin n)
    (hpositive : word.count (.pos a) = 0)
    (hnegative : word.count (.neg a) = 2) :
    Nonempty (CrosscapOccurrenceForm word a) := by
  have htotal : (word.map edgeOfDart).count a = 2 := by
    rw [count_edgeOfDart_eq_pos_add_neg, hpositive, hnegative]
  rcases exists_doubleOccurrenceForm_of_count_eq_two
      word a htotal with ⟨form⟩
  have hcount :=
    form.rotated.perm.count_eq (.pos a)
  rw [hpositive] at hcount
  cases hfirst : form.firstNegative <;>
    cases hsecond : form.secondNegative
  all_goals try
    simp [dart, hfirst, hsecond] at hcount
  exact ⟨
    { negative := true
      between := form.between
      remainder := form.remainder
      rotated := by
        simpa [dart, hfirst, hsecond] using form.rotated
      edge_not_mem_between := form.edge_not_mem_between
      edge_not_mem_remainder := form.edge_not_mem_remainder }⟩
theorem exists_oppositeOccurrenceForm {n : ℕ}
    (word : SignedWord n) (a : Fin n)
    (hpositive : word.count (.pos a) = 1)
    (hnegative : word.count (.neg a) = 1) :
    Nonempty (OppositeOccurrenceForm word a) := by
  have htotal : (word.map edgeOfDart).count a = 2 := by
    rw [count_edgeOfDart_eq_pos_add_neg, hpositive, hnegative]
  rcases exists_doubleOccurrenceForm_of_count_eq_two
      word a htotal with ⟨form⟩
  have hposCount :=
    form.rotated.perm.count_eq (.pos a)
  have hnegCount :=
    form.rotated.perm.count_eq (.neg a)
  rw [hpositive] at hposCount
  rw [hnegative] at hnegCount
  cases hfirst : form.firstNegative <;>
    cases hsecond : form.secondNegative
  · simp [dart, hfirst, hsecond] at hposCount
  · exact ⟨
      { between := form.between
        remainder := form.remainder
        rotated := by
          simpa [dart, hfirst, hsecond] using form.rotated
        edge_not_mem_between := form.edge_not_mem_between
        edge_not_mem_remainder := form.edge_not_mem_remainder }⟩
  · refine ⟨
      { between := form.remainder
        remainder := form.between
        rotated := ?_
        edge_not_mem_between := form.edge_not_mem_remainder
        edge_not_mem_remainder := form.edge_not_mem_between }⟩
    have hrotateAgain :
        (dart a form.firstNegative :: form.between ++
          dart a form.secondNegative :: form.remainder).IsRotated
            (.pos a :: form.remainder ++
              .neg a :: form.between) := by
      convert
        (List.isRotated_append
          (l := .neg a :: form.between)
          (l' := .pos a :: form.remainder)) using 1
      all_goals
        simp [dart, hfirst, hsecond, List.cons_append]
    exact form.rotated.trans hrotateAgain
  · simp [dart, hfirst, hsecond] at hnegCount
structure BoundaryOccurrenceForm {n : ℕ}
    (word : SignedWord n) (a : Fin n) where
  negative : Bool
  remainder : SignedWord n
  rotated : word.IsRotated (dart a negative :: remainder)
  edge_not_mem_remainder : a ∉ remainder.map edgeOfDart
inductive ActionablePairReductionFeature {n : ℕ}
    (word : SignedWord n)
  | boundary (a : Fin n) (form : BoundaryOccurrenceForm word a)
  | crosscap (a : Fin n) (form : CrosscapOccurrenceForm word a)
  | handle (a b : Fin n) (form : InterleavedOccurrenceForm word a b)
namespace ActionablePairReductionFeature
def residualWord {n : ℕ} {word : SignedWord n} :
    ActionablePairReductionFeature word →
      SignedWord n
  | .boundary _ form =>
      form.remainder
  | .crosscap _ form =>
      inverseWord form.remainder ++ form.between
  | .handle _ _ form =>
      form.remainder ++ form.beforeOutsideB ++
        form.beforeNegA ++ form.beforeB
theorem residualWord_length_lt {n : ℕ}
    {word : SignedWord n}
    (feature : ActionablePairReductionFeature word) :
    feature.residualWord.length < word.length := by
  cases feature with
  | boundary a form =>
      have hlength := form.rotated.perm.length_eq
      simp only [residualWord, List.length_cons] at hlength ⊢
      omega
  | crosscap a form =>
      have hlength := form.rotated.perm.length_eq
      simp only [residualWord, List.length_append,
        inverseWord_length, List.length_cons] at hlength ⊢
      omega
  | handle a b form =>
      have hlength := form.rotated.perm.length_eq
      simp only [residualWord, List.length_append,
        List.length_cons] at hlength ⊢
      omega
theorem count_residualWord_of_mem {n : ℕ}
    {word : SignedWord n}
    (feature : ActionablePairReductionFeature word)
    (e : Fin n)
    (he : e ∈ feature.residualWord.map edgeOfDart) :
    (word.map edgeOfDart).count e =
      (feature.residualWord.map edgeOfDart).count e := by
  cases feature with
  | boundary a form =>
      have hae : a ≠ e := by
        intro h
        subst e
        exact form.edge_not_mem_remainder he
      have hcount :=
        (form.rotated.map edgeOfDart).perm.count_eq e
      simp only [residualWord, List.map_cons,
        edgeOfDart_dart, List.count_cons] at hcount ⊢
      simp only [beq_iff_eq, hae, ↓reduceIte, add_zero] at hcount
      exact hcount
  | crosscap a form =>
      have haResidual :
          a ∉ (inverseWord form.remainder ++
            form.between).map edgeOfDart := by
        simp [map_edgeOfDart_inverseWord,
          form.edge_not_mem_remainder,
          form.edge_not_mem_between]
      have hae : a ≠ e := by
        intro h
        subst e
        exact haResidual he
      have hcount :=
        (form.rotated.map edgeOfDart).perm.count_eq e
      simp only [residualWord, List.map_cons, List.map_append,
        edgeOfDart_dart, List.count_cons,
        List.count_append] at hcount ⊢
      rw [map_edgeOfDart_inverseWord, List.count_reverse]
      simp [hae] at hcount
      omega
  | handle a b form =>
      have haResidual :
          a ∉ (form.remainder ++ form.beforeOutsideB ++
            form.beforeNegA ++ form.beforeB).map edgeOfDart := by
        simp [form.a_not_mem_remainder,
          form.a_not_mem_beforeOutsideB,
          form.a_not_mem_beforeNegA,
          form.a_not_mem_beforeB]
      have hbResidual :
          b ∉ (form.remainder ++ form.beforeOutsideB ++
            form.beforeNegA ++ form.beforeB).map edgeOfDart := by
        simp [form.b_not_mem_remainder,
          form.b_not_mem_beforeOutsideB,
          form.b_not_mem_beforeNegA,
          form.b_not_mem_beforeB]
      have hae : a ≠ e := by
        intro h
        subst e
        exact haResidual he
      have hbe : b ≠ e := by
        intro h
        subst e
        exact hbResidual he
      have hcount :=
        (form.rotated.map edgeOfDart).perm.count_eq e
      simp only [residualWord, List.map_cons, List.map_append,
        edgeOfDart_pos, edgeOfDart_neg, edgeOfDart_dart,
        List.count_cons,
        List.count_append] at hcount ⊢
      simp [hae, hbe] at hcount
      omega
theorem mem_source_of_mem_residualWord {n : ℕ}
    {word : SignedWord n}
    (feature : ActionablePairReductionFeature word)
    (e : Fin n)
    (he : e ∈ feature.residualWord.map edgeOfDart) :
    e ∈ word.map edgeOfDart := by
  apply List.count_pos_iff.mp
  rw [feature.count_residualWord_of_mem e he]
  exact List.count_pos_iff.mpr he
end ActionablePairReductionFeature
def Cancellation.lowerEdge {n : ℕ}
    (a e : Fin (n + 1)) (hne : e ≠ a) : Fin n :=
  (Cancellation.moveToLast a e).castPred (by
    intro hlast
    apply hne
    apply (Cancellation.moveToLast a).injective
    rw [hlast]
    simp [Cancellation.moveToLast])
@[simp]
theorem Cancellation.castSucc_lowerEdge {n : ℕ}
    (a e : Fin (n + 1)) (hne : e ≠ a) :
    (Cancellation.lowerEdge a e hne).castSucc =
      Cancellation.moveToLast a e := by
  simp [Cancellation.lowerEdge]
def Cancellation.restoreEdge {n : ℕ}
    (a : Fin (n + 1)) (e : Fin n) : Fin (n + 1) :=
  (Cancellation.moveToLast a).symm e.castSucc
@[simp]
theorem Cancellation.restoreEdge_lowerEdge {n : ℕ}
    (a e : Fin (n + 1)) (hne : e ≠ a) :
    Cancellation.restoreEdge a
        (Cancellation.lowerEdge a e hne) =
      e := by
  apply (Cancellation.moveToLast a).injective
  simp [Cancellation.restoreEdge]
@[simp]
def Cancellation.lowerDart {n : ℕ}
    (a : Fin (n + 1)) (d : SignedDart (Fin (n + 1)))
    (hne : edgeOfDart d ≠ a) : SignedDart (Fin n) :=
  match d with
  | .pos e => .pos (Cancellation.lowerEdge a e hne)
  | .neg e => .neg (Cancellation.lowerEdge a e hne)
theorem Cancellation.restoreEdge_edgeOfDart_lowerDart {n : ℕ}
    (a : Fin (n + 1)) (d : SignedDart (Fin (n + 1)))
    (hne : edgeOfDart d ≠ a) :
    Cancellation.restoreEdge a
        (edgeOfDart
          (Cancellation.lowerDart a d hne)) =
      edgeOfDart d := by
  cases d <;> exact Cancellation.restoreEdge_lowerEdge a _ hne
@[simp]
theorem Cancellation.contractDart_mapEquiv_moveToLast {n : ℕ}
    (a : Fin (n + 1)) (d : SignedDart (Fin (n + 1)))
    (hne : edgeOfDart d ≠ a) :
    P1.contractDart
        (SignedDart.mapEquiv
          (Cancellation.moveToLast a) d) =
      some (Cancellation.lowerDart a d hne) := by
  cases d with
  | pos e =>
      change
        P1.contractDart
            (.pos (Cancellation.moveToLast a e)) =
          some (.pos (Cancellation.lowerEdge a e hne))
      have hmove :
          Cancellation.moveToLast a e =
            (Cancellation.lowerEdge a e hne).castSucc :=
        (Cancellation.castSucc_lowerEdge a e hne).symm
      rw [hmove, P1.contractDart_pos_castSucc]
  | neg e =>
      change
        P1.contractDart
            (.neg (Cancellation.moveToLast a e)) =
          some (.neg (Cancellation.lowerEdge a e hne))
      have hmove :
          Cancellation.moveToLast a e =
            (Cancellation.lowerEdge a e hne).castSucc :=
        (Cancellation.castSucc_lowerEdge a e hne).symm
      rw [hmove, P1.contractDart_neg_castSucc]
def Cancellation.lowerWordAvoiding {n : ℕ}
    (a : Fin (n + 1)) :
    (word : SignedWord (n + 1)) →
      a ∉ word.map edgeOfDart →
      SignedWord n
  | [], _ => []
  | d :: word, ha =>
      Cancellation.lowerDart a d (by
        intro hedge
        apply ha
        simp [hedge]) ::
        Cancellation.lowerWordAvoiding a word (by
          intro htail
          apply ha
          simp [htail])
theorem Cancellation.lowerWordAvoiding_eq_lowerTail {n : ℕ}
    (a : Fin (n + 1))
    (word : SignedWord (n + 1))
    (ha : a ∉ word.map edgeOfDart) :
    Cancellation.lowerWordAvoiding a word ha =
      Cancellation.lowerTail a word := by
  induction word with
  | nil =>
      rfl
  | cons d word ih =>
      have hd : edgeOfDart d ≠ a := by
        intro hedge
        apply ha
        simp [hedge]
      have htail : a ∉ word.map edgeOfDart := by
        intro hmem
        apply ha
        simp [hmem]
      simp only [Cancellation.lowerWordAvoiding,
        Cancellation.lowerTail, Cancellation.renamedTail,
        List.map_cons, P1.contractWord, List.filterMap_cons]
      rw [Cancellation.contractDart_mapEquiv_moveToLast
        a d hd]
      simp only [List.cons.injEq, true_and]
      exact ih htail
theorem Cancellation.lowerTail_ne_nil_of_ne_nil {n : ℕ}
    (a : Fin (n + 1))
    (word : SignedWord (n + 1))
    (ha : a ∉ word.map edgeOfDart)
    (hne : word ≠ []) :
    Cancellation.lowerTail a word ≠ [] := by
  intro hlower
  have hretained :=
    Cancellation.retainWord_lowerTail a word ha
  rw [hlower] at hretained
  have hrenamed :
      Cancellation.renamedTail a word = [] := by
    simpa using hretained.symm
  apply hne
  simpa [Cancellation.renamedTail] using hrenamed
theorem Cancellation.restoreEdges_lowerTail {n : ℕ}
    (a : Fin (n + 1))
    (word : SignedWord (n + 1))
    (ha : a ∉ word.map edgeOfDart) :
    ((Cancellation.lowerTail a word).map
        edgeOfDart).map (Cancellation.restoreEdge a) =
      word.map edgeOfDart := by
  rw [← Cancellation.lowerWordAvoiding_eq_lowerTail
    a word ha]
  induction word with
  | nil =>
      rfl
  | cons d word ih =>
      have htail : a ∉ word.map edgeOfDart := by
        intro hmem
        apply ha
        simp [hmem]
      simp only [Cancellation.lowerWordAvoiding,
        List.map_cons, List.cons.injEq]
      constructor
      · exact
          Cancellation.restoreEdge_edgeOfDart_lowerDart
            a d _
      · exact ih htail
inductive ExtractedBlock (n : ℕ)
  | boundary (a : Fin n) (negative : Bool)
  | crosscap (a : Fin n) (negative : Bool)
  | handle (a b : Fin n)
namespace ExtractedBlock
def edges {n : ℕ} : ExtractedBlock n → List (Fin n)
  | .boundary a _ => [a]
  | .crosscap a _ => [a]
  | .handle a b => [a, b]
def word {n : ℕ} : ExtractedBlock n →
    SignedWord n
  | .boundary a negative => [dart a negative]
  | .crosscap a negative =>
      [dart a negative, dart a negative]
  | .handle a b =>
      [.pos a, .pos b, .neg a, .neg b]
def inverse {n : ℕ} : ExtractedBlock n → ExtractedBlock n
  | .boundary a negative => .boundary a (!negative)
  | .crosscap a negative => .crosscap a (!negative)
  | .handle a b => .handle b a
def lowerAvoiding {n : ℕ} (a : Fin (n + 1))
    (block : ExtractedBlock (n + 1))
    (ha : a ∉ block.edges) : ExtractedBlock n :=
  match block with
  | .boundary e negative =>
      .boundary
        (Cancellation.lowerEdge a e (by
          intro hea
          subst e
          exact ha (by simp [edges])))
        negative
  | .crosscap e negative =>
      .crosscap
        (Cancellation.lowerEdge a e (by
          intro hea
          subst e
          exact ha (by simp [edges])))
        negative
  | .handle e f =>
      .handle
        (Cancellation.lowerEdge a e (by
          intro hea
          subst e
          exact ha (by simp [edges])))
        (Cancellation.lowerEdge a f (by
          intro hfa
          subst f
          exact ha (by simp [edges])))
@[simp]
theorem word_inverse {n : ℕ} (block : ExtractedBlock n) :
    block.inverse.word = inverseWord block.word := by
  cases block with
  | boundary a negative =>
      cases negative <;> rfl
  | crosscap a negative =>
      cases negative <;> rfl
  | handle a b =>
      rfl
@[simp]
theorem edges_inverse {n : ℕ} (block : ExtractedBlock n) :
    block.inverse.edges = block.edges.reverse := by
  cases block <;> rfl
@[simp]
theorem mem_map_edgeOfDart_word_iff {n : ℕ}
    (block : ExtractedBlock n) (a : Fin n) :
    a ∈ block.word.map edgeOfDart ↔ a ∈ block.edges := by
  cases block with
  | boundary edge negative =>
      cases negative <;> simp [word, edges]
  | crosscap edge negative =>
      cases negative <;> simp [word, edges]
  | handle first second =>
      simp [word, edges]
      tauto
theorem word_lowerAvoiding {n : ℕ}
    (a : Fin (n + 1))
    (block : ExtractedBlock (n + 1))
    (ha : a ∉ block.edges) :
    (block.lowerAvoiding a ha).word =
      Cancellation.lowerTail a block.word := by
  have haWord : a ∉ block.word.map edgeOfDart := by
    simpa only [mem_map_edgeOfDart_word_iff] using ha
  rw [← Cancellation.lowerWordAvoiding_eq_lowerTail
    a block.word haWord]
  cases block with
  | boundary e negative =>
      cases negative <;>
        simp [lowerAvoiding, word,
          Cancellation.lowerWordAvoiding,
          Cancellation.lowerDart, dart]
  | crosscap e negative =>
      cases negative <;>
        simp [lowerAvoiding, word,
          Cancellation.lowerWordAvoiding,
          Cancellation.lowerDart, dart]
  | handle e f =>
      simp [lowerAvoiding, word,
        Cancellation.lowerWordAvoiding,
        Cancellation.lowerDart]
theorem edges_lowerAvoiding_map_restoreEdge {n : ℕ}
    (a : Fin (n + 1))
    (block : ExtractedBlock (n + 1))
    (ha : a ∉ block.edges) :
    (block.lowerAvoiding a ha).edges.map
        (Cancellation.restoreEdge a) =
      block.edges := by
  cases block <;>
    simp [lowerAvoiding, edges]
end ExtractedBlock
inductive CompletedBlock (n : ℕ)
  | crosscap (a : Fin n) (negative : Bool)
  | handle (a b : Fin n)
  | boundary (carrier hole : Fin n)
      (carrierNegative holeNegative : Bool)
namespace CompletedBlock
def word {n : ℕ} : CompletedBlock n →
    SignedWord n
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
def inverse {n : ℕ} : CompletedBlock n → CompletedBlock n
  | .crosscap a negative => .crosscap a (!negative)
  | .handle a b => .handle b a
  | .boundary carrier hole carrierNegative holeNegative =>
      .boundary carrier hole carrierNegative (!holeNegative)
def lowerAvoiding {n : ℕ} (a : Fin (n + 1))
    (block : CompletedBlock (n + 1))
    (ha : a ∉ block.edges) : CompletedBlock n :=
  match block with
  | .crosscap e negative =>
      .crosscap
        (Cancellation.lowerEdge a e (by
          intro hea
          subst e
          exact ha (by simp [edges])))
        negative
  | .handle e f =>
      .handle
        (Cancellation.lowerEdge a e (by
          intro hea
          subst e
          exact ha (by simp [edges])))
        (Cancellation.lowerEdge a f (by
          intro hfa
          subst f
          exact ha (by simp [edges])))
  | .boundary carrier hole carrierNegative holeNegative =>
      .boundary
        (Cancellation.lowerEdge a carrier (by
          intro hca
          subst carrier
          exact ha (by simp [edges])))
        (Cancellation.lowerEdge a hole (by
          intro hha
          subst hole
          exact ha (by simp [edges])))
        carrierNegative holeNegative
@[simp]
theorem word_inverse {n : ℕ} (block : CompletedBlock n) :
    block.inverse.word = inverseWord block.word := by
  cases block with
  | crosscap a negative =>
      cases negative <;> rfl
  | handle a b =>
      rfl
  | boundary carrier hole carrierNegative holeNegative =>
      cases carrierNegative <;>
        cases holeNegative <;> rfl
@[simp]
theorem edges_inverse {n : ℕ} (block : CompletedBlock n) :
    block.inverse.edges = block.edges.reverse := by
  cases block <;> rfl
theorem names_inverse_perm {n : ℕ} (block : CompletedBlock n) :
    block.inverse.names.Perm block.names := by
  cases block with
  | crosscap =>
      exact List.Perm.refl _
  | handle a b =>
      exact List.Perm.swap a b []
  | boundary =>
      exact List.Perm.refl _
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
theorem word_lowerAvoiding {n : ℕ}
    (a : Fin (n + 1))
    (block : CompletedBlock (n + 1))
    (ha : a ∉ block.edges) :
    (block.lowerAvoiding a ha).word =
      Cancellation.lowerTail a block.word := by
  have haWord : a ∉ block.word.map edgeOfDart := by
    simpa only [mem_map_edgeOfDart_word_iff] using ha
  rw [← Cancellation.lowerWordAvoiding_eq_lowerTail
    a block.word haWord]
  cases block with
  | crosscap e negative =>
      cases negative <;>
        simp [lowerAvoiding, word,
          Cancellation.lowerWordAvoiding,
          Cancellation.lowerDart, dart]
  | handle e f =>
      simp [lowerAvoiding, word,
        Cancellation.lowerWordAvoiding,
        Cancellation.lowerDart]
  | boundary carrier hole carrierNegative holeNegative =>
      cases carrierNegative <;>
        cases holeNegative <;>
          simp [lowerAvoiding, word, boundaryLoopWord,
            Cancellation.lowerWordAvoiding,
            Cancellation.lowerDart, dart]
theorem edges_lowerAvoiding_map_restoreEdge {n : ℕ}
    (a : Fin (n + 1))
    (block : CompletedBlock (n + 1))
    (ha : a ∉ block.edges) :
    (block.lowerAvoiding a ha).edges.map
        (Cancellation.restoreEdge a) =
      block.edges := by
  cases block <;>
    simp [lowerAvoiding, edges]
theorem names_lowerAvoiding_map_restoreEdge {n : ℕ}
    (a : Fin (n + 1))
    (block : CompletedBlock (n + 1))
    (ha : a ∉ block.edges) :
    (block.lowerAvoiding a ha).names.map
        (Cancellation.restoreEdge a) =
      block.names := by
  cases block <;>
    simp [lowerAvoiding, names]
end CompletedBlock
namespace BoundaryBlockCommute
def sourceWord {n : ℕ}
    (outer carrier hole : Fin n)
    (outerNegative holeNegative : Bool)
    (insideTail outsideTail : SignedWord n) :
    SignedWord n :=
  dart outer outerNegative ::
    (CompletedBlock.boundary carrier hole false
      holeNegative).word ++
    insideTail ++
    dart outer (!outerNegative) ::
    outsideTail
def targetWord {n : ℕ}
    (outer carrier hole : Fin n)
    (outerNegative holeNegative : Bool)
    (insideTail outsideTail : SignedWord n) :
    SignedWord n :=
  (CompletedBlock.boundary carrier hole false
      holeNegative).word ++
    dart outer outerNegative ::
    insideTail ++
    dart outer (!outerNegative) ::
    outsideTail
def negativeSourceWord {n : ℕ}
    (outer carrier hole : Fin n)
    (outerNegative holeNegative : Bool)
    (insideTail outsideTail : SignedWord n) :
    SignedWord n :=
  dart outer outerNegative ::
    (CompletedBlock.boundary carrier hole true
      holeNegative).word ++
    insideTail ++
    dart outer (!outerNegative) ::
    outsideTail
def negativeTargetWord {n : ℕ}
    (outer carrier hole : Fin n)
    (outerNegative holeNegative : Bool)
    (insideTail outsideTail : SignedWord n) :
    SignedWord n :=
  (CompletedBlock.boundary carrier hole true
      holeNegative).word ++
    dart outer outerNegative ::
    insideTail ++
    dart outer (!outerNegative) ::
    outsideTail
theorem exists_positiveNormalizationEquivalent {n : ℕ}
    (outer carrier hole : Fin n)
    (outerNegative holeNegative : Bool)
    (insideTail outsideTail : SignedWord n)
    (hcarrierHole : carrier ≠ hole)
    (hcarrierOuter : carrier ≠ outer)
    (hcarrierInside :
      carrier ∉ insideTail.map edgeOfDart)
    (hcarrierOutside :
      carrier ∉ outsideTail.map edgeOfDart)
    (validSource :
      (oneFace
        (sourceWord outer carrier hole outerNegative
          holeNegative insideTail outsideTail)).IsSurfaceValid) :
    ∃ validTarget :
        (oneFace
          (targetWord outer carrier hole outerNegative
            holeNegative insideTail outsideTail)).IsSurfaceValid,
      NormalizationEquivalent
        ⟨oneFace
          (sourceWord outer carrier hole outerNegative
            holeNegative insideTail outsideTail),
          validSource⟩
        ⟨oneFace
          (targetWord outer carrier hole outerNegative
            holeNegative insideTail outsideTail),
          validTarget⟩ := by
  let loopBody := [dart hole holeNegative]
  let separating :=
    insideTail ++
      [dart outer (!outerNegative)] ++ outsideTail
  let moved := [dart outer outerNegative]
  have hsourceRotated :
      (sourceWord outer carrier hole outerNegative
        holeNegative insideTail outsideTail).IsRotated
        ((LoopGrouping.source carrier
          loopBody separating moved).boundary 0) := by
    simpa [sourceWord, loopBody, separating, moved,
      CompletedBlock.word, boundaryLoopWord, dart,
      LoopGrouping.source, oneFace_boundary_zero,
      List.cons_append, List.append_assoc] using
      (List.isRotated_append
        (l := [dart outer outerNegative])
        (l' :=
          [SignedDart.pos carrier,
            dart hole holeNegative,
            SignedDart.neg carrier] ++
          insideTail ++
          [dart outer (!outerNegative)] ++
          outsideTail))
  let sourceRotation :=
    oneFaceSignedIsoOfIsRotated hsourceRotated
  let validLoopSource :
      (LoopGrouping.source carrier
        loopBody separating moved).IsSurfaceValid :=
    sourceRotation.isSurfaceValid validSource
  have htargetRotated :
      (LoopGrouping.target carrier
        loopBody separating moved).boundary 0 |>.IsRotated
          (targetWord outer carrier hole outerNegative
            holeNegative insideTail outsideTail) := by
    simpa [targetWord, loopBody, separating, moved,
      CompletedBlock.word, boundaryLoopWord, dart,
      List.cons_append, List.append_assoc] using
      (LoopGrouping.target_boundary_isRotated_grouped
        carrier loopBody separating moved)
  let targetRotation :=
    oneFaceSignedIsoOfIsRotated htargetRotated
  have hperm :
      ((sourceWord outer carrier hole outerNegative
          holeNegative insideTail outsideTail).map
        edgeOfDart).Perm
        ((targetWord outer carrier hole outerNegative
          holeNegative insideTail outsideTail).map
        edgeOfDart) := by
    rw [List.perm_iff_count]
    intro edge
    simp only [sourceWord, targetWord,
      CompletedBlock.word, boundaryLoopWord,
      List.map_cons, List.map_append,
      edgeOfDart_dart, List.count_cons,
      List.count_append]
    omega
  let validTarget :
      (oneFace
        (targetWord outer carrier hole outerNegative
          holeNegative insideTail outsideTail)).IsSurfaceValid :=
    oneFace_isSurfaceValid_of_edgePerm hperm validSource
  let validLoopTarget :
      (LoopGrouping.target carrier
        loopBody separating moved).IsSurfaceValid :=
    targetRotation.symm.isSurfaceValid validTarget
  have hcarrierBody :
      carrier ∉ loopBody.map edgeOfDart := by
    simp [loopBody, hcarrierHole]
  have hcarrierSeparating :
      carrier ∉ separating.map edgeOfDart := by
    simp [separating, hcarrierInside,
      hcarrierOuter, hcarrierOutside]
  have hcarrierMoved :
      carrier ∉ moved.map edgeOfDart := by
    simp [moved, hcarrierOuter]
  have hgroup :=
    LoopGrouping.normalizationEquivalent carrier
      loopBody separating moved
      hcarrierBody hcarrierSeparating hcarrierMoved
      validLoopSource validLoopTarget
  exact
    ⟨validTarget,
      (NormalizationEquivalent.ofSignedIso sourceRotation).trans
        (hgroup.trans
          (NormalizationEquivalent.ofSignedIso targetRotation))⟩
def negativeSourceSignedIso {n : ℕ}
    (outer carrier hole : Fin n)
    (outerNegative holeNegative : Bool)
    (insideTail outsideTail : SignedWord n)
    (hcarrierHole : carrier ≠ hole)
    (hcarrierOuter : carrier ≠ outer)
    (hcarrierInside :
      carrier ∉ insideTail.map edgeOfDart)
    (hcarrierOutside :
      carrier ∉ outsideTail.map edgeOfDart) :
    SignedPresentationIso
      (oneFace
        (negativeSourceWord outer carrier hole
          outerNegative holeNegative insideTail outsideTail))
      (oneFace
        (sourceWord outer carrier hole
          outerNegative holeNegative insideTail outsideTail)) where
  edgeRelabeling := Dyck.reverseEdgeRelabeling carrier
  faceEquiv := Equiv.refl _
  boundary_rotated := by
    intro f
    have houterMap (orientation : Bool) :
        (Dyck.reverseEdgeRelabeling carrier).mapDart
            (dart outer orientation) =
          dart outer orientation := by
      have houterCarrier : outer ≠ carrier :=
        hcarrierOuter.symm
      cases orientation <;>
        simp [dart, Dyck.reverseEdgeRelabeling,
          EdgeRelabeling.mapDart, houterCarrier]
    have hholeMap :
        (Dyck.reverseEdgeRelabeling carrier).mapDart
            (dart hole holeNegative) =
          dart hole holeNegative := by
      have hholeCarrier : hole ≠ carrier :=
        hcarrierHole.symm
      cases holeNegative <;>
        simp [dart, Dyck.reverseEdgeRelabeling,
          EdgeRelabeling.mapDart, hholeCarrier]
    rw [oneFace_boundary, oneFace_boundary]
    simp only [negativeSourceWord, sourceWord,
      CompletedBlock.word, boundaryLoopWord,
      List.map_cons, List.map_append]
    rw [Dyck.reverseEdgeRelabeling_word carrier
        insideTail hcarrierInside,
      Dyck.reverseEdgeRelabeling_word carrier
        outsideTail hcarrierOutside,
      houterMap outerNegative,
      houterMap (!outerNegative), hholeMap]
    simp only [dart, Bool.not_true, Bool.not_false,
      Dyck.reverseEdgeRelabeling_neg,
      Dyck.reverseEdgeRelabeling_pos,
      List.map_nil]
    exact List.IsRotated.refl _
def negativeTargetSignedIso {n : ℕ}
    (outer carrier hole : Fin n)
    (outerNegative holeNegative : Bool)
    (insideTail outsideTail : SignedWord n)
    (hcarrierHole : carrier ≠ hole)
    (hcarrierOuter : carrier ≠ outer)
    (hcarrierInside :
      carrier ∉ insideTail.map edgeOfDart)
    (hcarrierOutside :
      carrier ∉ outsideTail.map edgeOfDart) :
    SignedPresentationIso
      (oneFace
        (negativeTargetWord outer carrier hole
          outerNegative holeNegative insideTail outsideTail))
      (oneFace
        (targetWord outer carrier hole
          outerNegative holeNegative insideTail outsideTail)) where
  edgeRelabeling := Dyck.reverseEdgeRelabeling carrier
  faceEquiv := Equiv.refl _
  boundary_rotated := by
    intro f
    have houterMap (orientation : Bool) :
        (Dyck.reverseEdgeRelabeling carrier).mapDart
            (dart outer orientation) =
          dart outer orientation := by
      have houterCarrier : outer ≠ carrier :=
        hcarrierOuter.symm
      cases orientation <;>
        simp [dart, Dyck.reverseEdgeRelabeling,
          EdgeRelabeling.mapDart, houterCarrier]
    have hholeMap :
        (Dyck.reverseEdgeRelabeling carrier).mapDart
            (dart hole holeNegative) =
          dart hole holeNegative := by
      have hholeCarrier : hole ≠ carrier :=
        hcarrierHole.symm
      cases holeNegative <;>
        simp [dart, Dyck.reverseEdgeRelabeling,
          EdgeRelabeling.mapDart, hholeCarrier]
    rw [oneFace_boundary, oneFace_boundary]
    simp only [negativeTargetWord, targetWord,
      CompletedBlock.word, boundaryLoopWord,
      List.map_cons, List.map_append]
    rw [Dyck.reverseEdgeRelabeling_word carrier
        insideTail hcarrierInside,
      Dyck.reverseEdgeRelabeling_word carrier
        outsideTail hcarrierOutside,
      houterMap outerNegative,
      houterMap (!outerNegative), hholeMap]
    simp only [dart, Bool.not_true, Bool.not_false,
      Dyck.reverseEdgeRelabeling_neg,
      Dyck.reverseEdgeRelabeling_pos,
      List.map_nil]
    exact List.IsRotated.refl _
theorem exists_negativeNormalizationEquivalent {n : ℕ}
    (outer carrier hole : Fin n)
    (outerNegative holeNegative : Bool)
    (insideTail outsideTail : SignedWord n)
    (hcarrierHole : carrier ≠ hole)
    (hcarrierOuter : carrier ≠ outer)
    (hcarrierInside :
      carrier ∉ insideTail.map edgeOfDart)
    (hcarrierOutside :
      carrier ∉ outsideTail.map edgeOfDart)
    (validSource :
      (oneFace
        (negativeSourceWord outer carrier hole outerNegative
          holeNegative insideTail outsideTail)).IsSurfaceValid) :
    ∃ validTarget :
        (oneFace
          (negativeTargetWord outer carrier hole outerNegative
            holeNegative insideTail outsideTail)).IsSurfaceValid,
      NormalizationEquivalent
        ⟨oneFace
          (negativeSourceWord outer carrier hole outerNegative
            holeNegative insideTail outsideTail),
          validSource⟩
        ⟨oneFace
          (negativeTargetWord outer carrier hole outerNegative
            holeNegative insideTail outsideTail),
          validTarget⟩ := by
  let sourceIso :=
    negativeSourceSignedIso outer carrier hole
      outerNegative holeNegative insideTail outsideTail
      hcarrierHole hcarrierOuter
      hcarrierInside hcarrierOutside
  let validPositiveSource :
      (oneFace
        (sourceWord outer carrier hole outerNegative
          holeNegative insideTail outsideTail)).IsSurfaceValid :=
    sourceIso.isSurfaceValid validSource
  let positiveWitness :=
    exists_positiveNormalizationEquivalent
      outer carrier hole outerNegative holeNegative
      insideTail outsideTail hcarrierHole hcarrierOuter
      hcarrierInside hcarrierOutside validPositiveSource
  let validPositiveTarget := Classical.choose positiveWitness
  have hpositive := Classical.choose_spec positiveWitness
  let targetIso :=
    negativeTargetSignedIso outer carrier hole
      outerNegative holeNegative insideTail outsideTail
      hcarrierHole hcarrierOuter
      hcarrierInside hcarrierOutside
  let validTarget :
      (oneFace
        (negativeTargetWord outer carrier hole outerNegative
          holeNegative insideTail outsideTail)).IsSurfaceValid :=
    targetIso.symm.isSurfaceValid validPositiveTarget
  exact
    ⟨validTarget,
      (NormalizationEquivalent.ofSignedIso sourceIso).trans
        (hpositive.trans
          (NormalizationEquivalent.ofSignedIso targetIso).symm)⟩
end BoundaryBlockCommute
namespace BoundarySingletonClosure
end BoundarySingletonClosure
namespace BoundaryAtomRotate
def sourceWord {n : ℕ}
    (carrier hole : Fin n)
    (carrierNegative holeNegative : Bool)
    (insideTail outsideTail : SignedWord n) :
    SignedWord n :=
  dart carrier carrierNegative ::
    dart hole holeNegative ::
    insideTail ++
    dart carrier (!carrierNegative) ::
    outsideTail
def targetWord {n : ℕ}
    (carrier hole : Fin n)
    (carrierNegative holeNegative : Bool)
    (insideTail outsideTail : SignedWord n) :
    SignedWord n :=
  dart carrier carrierNegative ::
    insideTail ++
    dart hole holeNegative ::
    dart carrier (!carrierNegative) ::
    outsideTail
theorem exists_normalizationEquivalent {n : ℕ}
    (carrier hole : Fin n)
    (carrierNegative holeNegative : Bool)
    (insideTail outsideTail : SignedWord n)
    (hcarrierHole : carrier ≠ hole)
    (hcarrierInside :
      carrier ∉ insideTail.map edgeOfDart)
    (hcarrierOutside :
      carrier ∉ outsideTail.map edgeOfDart)
    (validSource :
      (oneFace
        (sourceWord carrier hole carrierNegative
          holeNegative insideTail outsideTail)).IsSurfaceValid) :
    ∃ validTarget :
        (oneFace
          (targetWord carrier hole carrierNegative
            holeNegative insideTail outsideTail)).IsSurfaceValid,
      NormalizationEquivalent
        ⟨oneFace
          (sourceWord carrier hole carrierNegative
            holeNegative insideTail outsideTail),
          validSource⟩
        ⟨oneFace
          (targetWord carrier hole carrierNegative
            holeNegative insideTail outsideTail),
          validTarget⟩ := by
  let raw := [dart hole holeNegative]
  have hcarrierRaw :
      carrier ∉ raw.map edgeOfDart := by
    simp [raw, hcarrierHole]
  cases carrierNegative
  · have hsource :
        Dyck.source carrier raw insideTail outsideTail =
          oneFace
            (sourceWord carrier hole false
              holeNegative insideTail outsideTail) := by
      simp [raw, sourceWord, Dyck.source,
        dart, List.cons_append, List.append_assoc]
    have htargetRotated :
        (Dyck.target carrier raw insideTail
            outsideTail).boundary 0 |>.IsRotated
          (targetWord carrier hole false
            holeNegative insideTail outsideTail) := by
      simp only [Dyck.target, oneFace_boundary_zero]
      convert
        (List.isRotated_append
          (l :=
            raw ++ [.neg carrier] ++ outsideTail)
          (l' := [.pos carrier] ++ insideTail)) using 1 <;>
        simp [raw, targetWord, dart,
          List.cons_append, List.append_assoc]
    let targetRotation :=
      oneFaceSignedIsoOfIsRotated htargetRotated
    let validDyckSource :
        (Dyck.source carrier raw insideTail
          outsideTail).IsSurfaceValid := by
      rw [hsource]
      exact validSource
    let validDyckTarget :=
      Dyck.target_isSurfaceValid carrier raw insideTail
        outsideTail validDyckSource
    let validTarget :
        (oneFace
          (targetWord carrier hole false
            holeNegative insideTail outsideTail)).IsSurfaceValid :=
      targetRotation.isSurfaceValid validDyckTarget
    have hdyck :=
      Dyck.normalizationEquivalent carrier raw insideTail
        outsideTail hcarrierRaw hcarrierInside
        hcarrierOutside validDyckSource validDyckTarget
    have hsourceEquivalent :
        NormalizationEquivalent
          ⟨oneFace
            (sourceWord carrier hole false
              holeNegative insideTail outsideTail),
            validSource⟩
          ⟨Dyck.source carrier raw insideTail outsideTail,
            validDyckSource⟩ := by
      simpa only [hsource] using
        (NormalizationEquivalent.refl
          ⟨oneFace
            (sourceWord carrier hole false
              holeNegative insideTail outsideTail),
            validSource⟩)
    exact
      ⟨validTarget,
        hsourceEquivalent.trans
          (hdyck.trans
            (NormalizationEquivalent.ofSignedIso
              targetRotation))⟩
  · have hsource :
        Dyck.negativeSource carrier raw insideTail
            outsideTail =
          oneFace
            (sourceWord carrier hole true
              holeNegative insideTail outsideTail) := by
      simp [raw, sourceWord,
        Dyck.negativeSource, dart,
        List.cons_append, List.append_assoc]
    have htargetRotated :
        (Dyck.negativeTarget carrier raw insideTail
            outsideTail).boundary 0 |>.IsRotated
          (targetWord carrier hole true
            holeNegative insideTail outsideTail) := by
      simp only [Dyck.negativeTarget,
        oneFace_boundary_zero]
      convert
        (List.isRotated_append
          (l :=
            raw ++ [.pos carrier] ++ outsideTail)
          (l' := [.neg carrier] ++ insideTail)) using 1 <;>
        simp [raw, targetWord, dart,
          List.cons_append, List.append_assoc]
    let targetRotation :=
      oneFaceSignedIsoOfIsRotated htargetRotated
    let validDyckSource :
        (Dyck.negativeSource carrier raw insideTail
          outsideTail).IsSurfaceValid := by
      rw [hsource]
      exact validSource
    let validDyckTarget :=
      Dyck.negativeTarget_isSurfaceValid carrier raw
        insideTail outsideTail validDyckSource
    let validTarget :
        (oneFace
          (targetWord carrier hole true
            holeNegative insideTail outsideTail)).IsSurfaceValid :=
      targetRotation.isSurfaceValid validDyckTarget
    have hdyck :=
      Dyck.negativeNormalizationEquivalent carrier raw
        insideTail outsideTail hcarrierRaw hcarrierInside
        hcarrierOutside validDyckSource validDyckTarget
    have hsourceEquivalent :
        NormalizationEquivalent
          ⟨oneFace
            (sourceWord carrier hole true
              holeNegative insideTail outsideTail),
            validSource⟩
          ⟨Dyck.negativeSource carrier raw insideTail
              outsideTail,
            validDyckSource⟩ := by
      simpa only [hsource] using
        (NormalizationEquivalent.refl
          ⟨oneFace
            (sourceWord carrier hole true
              holeNegative insideTail outsideTail),
            validSource⟩)
    exact
      ⟨validTarget,
        hsourceEquivalent.trans
          (hdyck.trans
            (NormalizationEquivalent.ofSignedIso
              targetRotation))⟩
end BoundaryAtomRotate
namespace CrosscapBlockCommute
def positiveSourceWord {n : ℕ}
    (outer carrier : Fin n)
    (insideTail outsideTail : SignedWord n) :
    SignedWord n :=
  .pos outer :: .pos carrier :: .pos carrier ::
    insideTail ++ .neg outer :: outsideTail
def positiveTargetWord {n : ℕ}
    (outer carrier : Fin n)
    (insideTail outsideTail : SignedWord n) :
    SignedWord n :=
  [.pos outer, .pos outer, .neg carrier] ++
    insideTail ++ .pos carrier :: inverseWord outsideTail
def sourceWord {n : ℕ}
    (outer carrier : Fin n)
    (outerNegative carrierNegative : Bool)
    (insideTail outsideTail : SignedWord n) :
    SignedWord n :=
  dart outer outerNegative ::
    dart carrier carrierNegative ::
    dart carrier carrierNegative ::
    insideTail ++ dart outer (!outerNegative) ::
      outsideTail
def targetWord {n : ℕ}
    (outer carrier : Fin n)
    (outerNegative carrierNegative : Bool)
    (insideTail outsideTail : SignedWord n) :
    SignedWord n :=
  [dart outer outerNegative,
    dart outer outerNegative,
    dart carrier (!carrierNegative)] ++
    insideTail ++ dart carrier carrierNegative ::
      inverseWord outsideTail
def orientationRelabeling {n : ℕ}
    (outer carrier : Fin n)
    (outerNegative carrierNegative : Bool) :
    EdgeRelabeling (Fin n) (Fin n) :=
  signedRelabeling (Equiv.refl _) fun edge ↦
    if edge = outer then outerNegative
    else if edge = carrier then carrierNegative
    else false
@[simp]
theorem orientationRelabeling_mapDart_outer {n : ℕ}
    (outer carrier : Fin n)
    (outerNegative carrierNegative : Bool) :
    (orientationRelabeling outer carrier
      outerNegative carrierNegative).mapDart
        (dart outer outerNegative) =
      .pos outer := by
  simpa [orientationRelabeling] using
    (signedRelabeling_mapDart_dart_self
      (Equiv.refl (Fin n))
      (fun edge ↦
        if edge = outer then outerNegative
        else if edge = carrier then carrierNegative
        else false)
      outer)
@[simp]
theorem orientationRelabeling_mapDart_outer_opposite {n : ℕ}
    (outer carrier : Fin n)
    (outerNegative carrierNegative : Bool) :
    (orientationRelabeling outer carrier
      outerNegative carrierNegative).mapDart
        (dart outer (!outerNegative)) =
      .neg outer := by
  simpa [orientationRelabeling] using
    (signedRelabeling_mapDart_dart_not_self
      (Equiv.refl (Fin n))
      (fun edge ↦
        if edge = outer then outerNegative
        else if edge = carrier then carrierNegative
        else false)
      outer)
@[simp]
theorem orientationRelabeling_mapDart_carrier {n : ℕ}
    (outer carrier : Fin n)
    (outerNegative carrierNegative : Bool)
    (hcarrierOuter : carrier ≠ outer) :
    (orientationRelabeling outer carrier
      outerNegative carrierNegative).mapDart
        (dart carrier carrierNegative) =
      .pos carrier := by
  simpa [orientationRelabeling, hcarrierOuter] using
    (signedRelabeling_mapDart_dart_self
      (Equiv.refl (Fin n))
      (fun edge ↦
        if edge = outer then outerNegative
        else if edge = carrier then carrierNegative
        else false)
      carrier)
@[simp]
theorem orientationRelabeling_mapDart_carrier_opposite {n : ℕ}
    (outer carrier : Fin n)
    (outerNegative carrierNegative : Bool)
    (hcarrierOuter : carrier ≠ outer) :
    (orientationRelabeling outer carrier
      outerNegative carrierNegative).mapDart
        (dart carrier (!carrierNegative)) =
      .neg carrier := by
  simpa [orientationRelabeling, hcarrierOuter] using
    (signedRelabeling_mapDart_dart_not_self
      (Equiv.refl (Fin n))
      (fun edge ↦
        if edge = outer then outerNegative
        else if edge = carrier then carrierNegative
        else false)
      carrier)
theorem orientationRelabeling_word {n : ℕ}
    (outer carrier : Fin n)
    (outerNegative carrierNegative : Bool)
    (word : SignedWord n)
    (houter : outer ∉ word.map edgeOfDart)
    (hcarrier : carrier ∉ word.map edgeOfDart) :
    word.map
        (orientationRelabeling outer carrier
          outerNegative carrierNegative).mapDart =
      word := by
  induction word with
  | nil =>
      rfl
  | cons head tail ih =>
      have hheadOuter : edgeOfDart head ≠ outer := by
        intro heq
        apply houter
        simp [heq]
      have hheadCarrier : edgeOfDart head ≠ carrier := by
        intro heq
        apply hcarrier
        simp [heq]
      have htailOuter :
          outer ∉ tail.map edgeOfDart := by
        intro hmem
        exact houter (by simp [hmem])
      have htailCarrier :
          carrier ∉ tail.map edgeOfDart := by
        intro hmem
        exact hcarrier (by simp [hmem])
      rw [List.map_cons, ih htailOuter htailCarrier]
      congr 1
      cases head <;>
        simp_all [orientationRelabeling,
          signedRelabeling, EdgeRelabeling.mapDart]
def sourceSignedIso {n : ℕ}
    (outer carrier : Fin n)
    (outerNegative carrierNegative : Bool)
    (insideTail outsideTail : SignedWord n)
    (hcarrierOuter : carrier ≠ outer)
    (hcarrierInside :
      carrier ∉ insideTail.map edgeOfDart)
    (hcarrierOutside :
      carrier ∉ outsideTail.map edgeOfDart)
    (houterInside :
      outer ∉ insideTail.map edgeOfDart)
    (houterOutside :
      outer ∉ outsideTail.map edgeOfDart) :
    SignedPresentationIso
      (oneFace
        (sourceWord outer carrier
          outerNegative carrierNegative
          insideTail outsideTail))
      (oneFace
        (positiveSourceWord outer carrier
          insideTail outsideTail)) where
  edgeRelabeling :=
    orientationRelabeling outer carrier
      outerNegative carrierNegative
  faceEquiv := Equiv.refl _
  boundary_rotated := by
    intro face
    rw [oneFace_boundary, oneFace_boundary]
    simp only [sourceWord, positiveSourceWord,
      List.map_cons, List.map_append]
    rw [
      orientationRelabeling_word outer carrier
        outerNegative carrierNegative
        insideTail houterInside hcarrierInside,
      orientationRelabeling_word outer carrier
        outerNegative carrierNegative
        outsideTail houterOutside hcarrierOutside,
      orientationRelabeling_mapDart_outer
        outer carrier outerNegative carrierNegative,
      orientationRelabeling_mapDart_outer_opposite
        outer carrier outerNegative carrierNegative,
      orientationRelabeling_mapDart_carrier
        outer carrier outerNegative carrierNegative
        hcarrierOuter]
def targetSignedIso {n : ℕ}
    (outer carrier : Fin n)
    (outerNegative carrierNegative : Bool)
    (insideTail outsideTail : SignedWord n)
    (hcarrierOuter : carrier ≠ outer)
    (hcarrierInside :
      carrier ∉ insideTail.map edgeOfDart)
    (hcarrierOutside :
      carrier ∉ outsideTail.map edgeOfDart)
    (houterInside :
      outer ∉ insideTail.map edgeOfDart)
    (houterOutside :
      outer ∉ outsideTail.map edgeOfDart) :
    SignedPresentationIso
      (oneFace
        (targetWord outer carrier
          outerNegative carrierNegative
          insideTail outsideTail))
      (oneFace
        (positiveTargetWord outer carrier
          insideTail outsideTail)) where
  edgeRelabeling :=
    orientationRelabeling outer carrier
      outerNegative carrierNegative
  faceEquiv := Equiv.refl _
  boundary_rotated := by
    intro face
    have houterInverseOutside :
        outer ∉
          (inverseWord outsideTail).map edgeOfDart := by
      simpa [map_edgeOfDart_inverseWord] using
        houterOutside
    have hcarrierInverseOutside :
        carrier ∉
          (inverseWord outsideTail).map edgeOfDart := by
      simpa [map_edgeOfDart_inverseWord] using
        hcarrierOutside
    rw [oneFace_boundary, oneFace_boundary]
    simp only [targetWord, positiveTargetWord,
      List.map_cons, List.map_append]
    rw [
      orientationRelabeling_word outer carrier
        outerNegative carrierNegative
        insideTail houterInside hcarrierInside,
      orientationRelabeling_word outer carrier
        outerNegative carrierNegative
        (inverseWord outsideTail)
        houterInverseOutside hcarrierInverseOutside,
      orientationRelabeling_mapDart_outer
        outer carrier outerNegative carrierNegative,
      orientationRelabeling_mapDart_carrier
        outer carrier outerNegative carrierNegative
        hcarrierOuter,
      orientationRelabeling_mapDart_carrier_opposite
        outer carrier outerNegative carrierNegative
        hcarrierOuter]
    simp only [List.cons_append, List.nil_append, List.map_nil]
    exact List.IsRotated.refl _
theorem exists_positiveNormalizationEquivalent {n : ℕ}
    (outer carrier : Fin n)
    (insideTail outsideTail : SignedWord n)
    (hcarrierOuter : carrier ≠ outer)
    (hcarrierInside :
      carrier ∉ insideTail.map edgeOfDart)
    (hcarrierOutside :
      carrier ∉ outsideTail.map edgeOfDart)
    (houterInside :
      outer ∉ insideTail.map edgeOfDart)
    (houterOutside :
      outer ∉ outsideTail.map edgeOfDart)
    (validSource :
      (oneFace
        (positiveSourceWord outer carrier
          insideTail outsideTail)).IsSurfaceValid) :
    ∃ validTarget :
        (oneFace
          (positiveTargetWord outer carrier
            insideTail outsideTail)).IsSurfaceValid,
      NormalizationEquivalent
        ⟨oneFace
          (positiveSourceWord outer carrier
            insideTail outsideTail),
          validSource⟩
        ⟨oneFace
          (positiveTargetWord outer carrier
            insideTail outsideTail),
          validTarget⟩ := by
  let adjacentX :=
    insideTail ++ [.neg outer] ++ outsideTail
  let adjacentY : SignedWord n :=
    [.pos outer]
  have hsourceRotated :
      (positiveSourceWord outer carrier
        insideTail outsideTail).IsRotated
        ((Crosscap.adjacentSource carrier
          adjacentX adjacentY).boundary 0) := by
    simpa [positiveSourceWord, adjacentX, adjacentY,
      Crosscap.adjacentSource, oneFace_boundary_zero,
      List.cons_append, List.append_assoc] using
      (List.isRotated_append
        (l := [SignedDart.pos outer])
        (l' :=
          [SignedDart.pos carrier,
            SignedDart.pos carrier] ++
          insideTail ++ [SignedDart.neg outer] ++
          outsideTail))
  let sourceRotation :=
    oneFaceSignedIsoOfIsRotated hsourceRotated
  let validAdjacentSource :
      (Crosscap.adjacentSource carrier
        adjacentX adjacentY).IsSurfaceValid :=
    sourceRotation.isSurfaceValid validSource
  have hcarrierAdjacentX :
      carrier ∉ adjacentX.map edgeOfDart := by
    simp [adjacentX, hcarrierInside,
      hcarrierOuter, hcarrierOutside]
  have hcarrierAdjacentY :
      carrier ∉ adjacentY.map edgeOfDart := by
    simp [adjacentY, hcarrierOuter]
  let validAdjacentTarget :=
    Crosscap.adjacentTarget_isSurfaceValid carrier
      adjacentX adjacentY validAdjacentSource
  have hadjacent :=
    Crosscap.adjacentNormalizationEquivalent carrier
      adjacentX adjacentY
      hcarrierAdjacentX hcarrierAdjacentY
      validAdjacentSource validAdjacentTarget
  let groupingX :=
    SignedDart.pos carrier ::
      inverseWord outsideTail
  let groupingY :=
    inverseWord insideTail ++
      [SignedDart.pos carrier]
  have hadjacentTargetRotated :
      (Crosscap.adjacentTarget carrier
        adjacentX adjacentY).boundary 0 |>.IsRotated
        ((Crosscap.source outer
          groupingX groupingY).boundary 0) := by
    simpa [adjacentX, adjacentY, groupingX, groupingY,
      Crosscap.adjacentTarget, Crosscap.source,
      oneFace_boundary_zero, inverseWord,
      SignedDart.flip, Function.comp_def,
      List.cons_append, List.append_assoc] using
      (List.isRotated_append
        (l := [SignedDart.pos carrier])
        (l' :=
          [SignedDart.pos outer,
            SignedDart.pos carrier] ++
          inverseWord outsideTail ++
          [SignedDart.pos outer] ++
          inverseWord insideTail))
  let groupingRotation :=
    oneFaceSignedIsoOfIsRotated
      hadjacentTargetRotated
  let validGroupingSource :
      (Crosscap.source outer
        groupingX groupingY).IsSurfaceValid :=
    groupingRotation.isSurfaceValid validAdjacentTarget
  have houterGroupingX :
      outer ∉ groupingX.map edgeOfDart := by
    simp [groupingX, hcarrierOuter.symm,
      map_edgeOfDart_inverseWord, houterOutside]
  have houterGroupingY :
      outer ∉ groupingY.map edgeOfDart := by
    simp [groupingY, map_edgeOfDart_inverseWord,
      houterInside, hcarrierOuter.symm]
  let validGroupingTarget :=
    Crosscap.target_isSurfaceValid outer
      groupingX groupingY validGroupingSource
  have hgrouping :=
    Crosscap.normalizationEquivalent outer
      groupingX groupingY
      houterGroupingX houterGroupingY
      validGroupingSource validGroupingTarget
  have hinverseGroupingY :
      inverseWord groupingY =
        SignedDart.neg carrier :: insideTail := by
    simp [groupingY, inverseWord_append]
    rfl
  have htargetRotated :
      (Crosscap.target outer
        groupingX groupingY).boundary 0 |>.IsRotated
        (positiveTargetWord outer carrier
          insideTail outsideTail) := by
    simpa [positiveTargetWord, groupingX, groupingY,
      Crosscap.target, oneFace_boundary_zero,
      hinverseGroupingY, List.cons_append,
      List.append_assoc] using
      (List.isRotated_append
        (l :=
          SignedDart.pos carrier ::
            inverseWord outsideTail)
        (l' :=
          [SignedDart.pos outer,
            SignedDart.pos outer,
            SignedDart.neg carrier] ++
          insideTail))
  let targetRotation :=
    oneFaceSignedIsoOfIsRotated htargetRotated
  let validTarget :
      (oneFace
        (positiveTargetWord outer carrier
          insideTail outsideTail)).IsSurfaceValid :=
    targetRotation.isSurfaceValid validGroupingTarget
  exact
    ⟨validTarget,
      (NormalizationEquivalent.ofSignedIso sourceRotation).trans
        (hadjacent.trans
          ((NormalizationEquivalent.ofSignedIso
              groupingRotation).trans
            (hgrouping.trans
              (NormalizationEquivalent.ofSignedIso
                targetRotation))))⟩
theorem exists_normalizationEquivalent {n : ℕ}
    (outer carrier : Fin n)
    (outerNegative carrierNegative : Bool)
    (insideTail outsideTail : SignedWord n)
    (hcarrierOuter : carrier ≠ outer)
    (hcarrierInside :
      carrier ∉ insideTail.map edgeOfDart)
    (hcarrierOutside :
      carrier ∉ outsideTail.map edgeOfDart)
    (houterInside :
      outer ∉ insideTail.map edgeOfDart)
    (houterOutside :
      outer ∉ outsideTail.map edgeOfDart)
    (validSource :
      (oneFace
        (sourceWord outer carrier
          outerNegative carrierNegative
          insideTail outsideTail)).IsSurfaceValid) :
    ∃ validTarget :
        (oneFace
          (targetWord outer carrier
            outerNegative carrierNegative
            insideTail outsideTail)).IsSurfaceValid,
      NormalizationEquivalent
        ⟨oneFace
          (sourceWord outer carrier
            outerNegative carrierNegative
            insideTail outsideTail),
          validSource⟩
        ⟨oneFace
          (targetWord outer carrier
            outerNegative carrierNegative
            insideTail outsideTail),
          validTarget⟩ := by
  let sourceIso :=
    sourceSignedIso outer carrier
      outerNegative carrierNegative
      insideTail outsideTail hcarrierOuter
      hcarrierInside hcarrierOutside
      houterInside houterOutside
  let validPositiveSource :
      (oneFace
        (positiveSourceWord outer carrier
          insideTail outsideTail)).IsSurfaceValid :=
    sourceIso.isSurfaceValid validSource
  let positiveWitness :=
    exists_positiveNormalizationEquivalent
      outer carrier insideTail outsideTail
      hcarrierOuter hcarrierInside hcarrierOutside
      houterInside houterOutside validPositiveSource
  let validPositiveTarget :=
    Classical.choose positiveWitness
  have hpositive :=
    Classical.choose_spec positiveWitness
  let targetIso :=
    targetSignedIso outer carrier
      outerNegative carrierNegative
      insideTail outsideTail hcarrierOuter
      hcarrierInside hcarrierOutside
      houterInside houterOutside
  let validTarget :
      (oneFace
        (targetWord outer carrier
          outerNegative carrierNegative
          insideTail outsideTail)).IsSurfaceValid :=
    targetIso.symm.isSurfaceValid validPositiveTarget
  exact
    ⟨validTarget,
      (NormalizationEquivalent.ofSignedIso sourceIso).trans
        (hpositive.trans
          (NormalizationEquivalent.ofSignedIso
            targetIso).symm)⟩
end CrosscapBlockCommute
namespace HandleBlockCommute
def positiveSourceWord {n : ℕ}
    (outer first second : Fin n)
    (insideTail outsideTail : SignedWord n) :
    SignedWord n :=
  [.pos outer, .pos first, .pos second,
    .neg first, .neg second] ++
    insideTail ++ .neg outer :: outsideTail
def positiveTargetWord {n : ℕ}
    (outer first second : Fin n)
    (insideTail outsideTail : SignedWord n) :
    SignedWord n :=
  [.pos first, .pos second, .neg first,
    .neg second, .pos outer] ++
    insideTail ++ .neg outer :: outsideTail
def negativeSourceWord {n : ℕ}
    (outer first second : Fin n)
    (insideTail outsideTail : SignedWord n) :
    SignedWord n :=
  [.neg outer, .pos first, .pos second,
    .neg first, .neg second] ++
    insideTail ++ .pos outer :: outsideTail
def negativeTargetWord {n : ℕ}
    (outer first second : Fin n)
    (insideTail outsideTail : SignedWord n) :
    SignedWord n :=
  [.pos first, .pos second, .neg first,
    .neg second, .neg outer] ++
    insideTail ++ .pos outer :: outsideTail
def sourceWord {n : ℕ}
    (outer first second : Fin n)
    (outerNegative : Bool)
    (insideTail outsideTail : SignedWord n) :
    SignedWord n :=
  if outerNegative then
    negativeSourceWord outer first second
      insideTail outsideTail
  else
    positiveSourceWord outer first second
      insideTail outsideTail
def targetWord {n : ℕ}
    (outer first second : Fin n)
    (outerNegative : Bool)
    (insideTail outsideTail : SignedWord n) :
    SignedWord n :=
  if outerNegative then
    negativeTargetWord outer first second
      insideTail outsideTail
  else
    positiveTargetWord outer first second
      insideTail outsideTail
def negativeSourceSignedIso {n : ℕ}
    (outer first second : Fin n)
    (insideTail outsideTail : SignedWord n)
    (hfirstOuter : first ≠ outer)
    (hsecondOuter : second ≠ outer)
    (houterInside :
      outer ∉ insideTail.map edgeOfDart)
    (houterOutside :
      outer ∉ outsideTail.map edgeOfDart) :
    SignedPresentationIso
      (oneFace
        (negativeSourceWord outer first second
          insideTail outsideTail))
      (oneFace
        (positiveSourceWord outer first second
          insideTail outsideTail)) where
  edgeRelabeling := Dyck.reverseEdgeRelabeling outer
  faceEquiv := Equiv.refl _
  boundary_rotated := by
    intro face
    have hfirstPos :
        (Dyck.reverseEdgeRelabeling outer).mapDart
            (.pos first) =
          .pos first := by
      simpa using
        (Dyck.reverseEdgeRelabeling_of_ne
          outer first hfirstOuter false)
    have hfirstNeg :
        (Dyck.reverseEdgeRelabeling outer).mapDart
            (.neg first) =
          .neg first := by
      simpa using
        (Dyck.reverseEdgeRelabeling_of_ne
          outer first hfirstOuter true)
    have hsecondPos :
        (Dyck.reverseEdgeRelabeling outer).mapDart
            (.pos second) =
          .pos second := by
      simpa using
        (Dyck.reverseEdgeRelabeling_of_ne
          outer second hsecondOuter false)
    have hsecondNeg :
        (Dyck.reverseEdgeRelabeling outer).mapDart
            (.neg second) =
          .neg second := by
      simpa using
        (Dyck.reverseEdgeRelabeling_of_ne
          outer second hsecondOuter true)
    rw [oneFace_boundary, oneFace_boundary]
    simp only [negativeSourceWord,
      positiveSourceWord, List.map_append,
      List.map_cons]
    rw [Dyck.reverseEdgeRelabeling_word outer
        insideTail houterInside,
      Dyck.reverseEdgeRelabeling_word outer
        outsideTail houterOutside,
      hfirstPos, hsecondPos,
      hfirstNeg, hsecondNeg]
    simp only [Dyck.reverseEdgeRelabeling_neg,
      Dyck.reverseEdgeRelabeling_pos, List.map_nil]
    exact List.IsRotated.refl _
def negativeTargetSignedIso {n : ℕ}
    (outer first second : Fin n)
    (insideTail outsideTail : SignedWord n)
    (hfirstOuter : first ≠ outer)
    (hsecondOuter : second ≠ outer)
    (houterInside :
      outer ∉ insideTail.map edgeOfDart)
    (houterOutside :
      outer ∉ outsideTail.map edgeOfDart) :
    SignedPresentationIso
      (oneFace
        (negativeTargetWord outer first second
          insideTail outsideTail))
      (oneFace
        (positiveTargetWord outer first second
          insideTail outsideTail)) where
  edgeRelabeling := Dyck.reverseEdgeRelabeling outer
  faceEquiv := Equiv.refl _
  boundary_rotated := by
    intro face
    have hfirstPos :
        (Dyck.reverseEdgeRelabeling outer).mapDart
            (.pos first) =
          .pos first := by
      simpa using
        (Dyck.reverseEdgeRelabeling_of_ne
          outer first hfirstOuter false)
    have hfirstNeg :
        (Dyck.reverseEdgeRelabeling outer).mapDart
            (.neg first) =
          .neg first := by
      simpa using
        (Dyck.reverseEdgeRelabeling_of_ne
          outer first hfirstOuter true)
    have hsecondPos :
        (Dyck.reverseEdgeRelabeling outer).mapDart
            (.pos second) =
          .pos second := by
      simpa using
        (Dyck.reverseEdgeRelabeling_of_ne
          outer second hsecondOuter false)
    have hsecondNeg :
        (Dyck.reverseEdgeRelabeling outer).mapDart
            (.neg second) =
          .neg second := by
      simpa using
        (Dyck.reverseEdgeRelabeling_of_ne
          outer second hsecondOuter true)
    rw [oneFace_boundary, oneFace_boundary]
    simp only [negativeTargetWord,
      positiveTargetWord, List.map_append,
      List.map_cons]
    rw [Dyck.reverseEdgeRelabeling_word outer
        insideTail houterInside,
      Dyck.reverseEdgeRelabeling_word outer
        outsideTail houterOutside,
      hfirstPos, hsecondPos,
      hfirstNeg, hsecondNeg]
    simp only [Dyck.reverseEdgeRelabeling_neg,
      Dyck.reverseEdgeRelabeling_pos, List.map_nil]
    exact List.IsRotated.refl _
private theorem exists_positiveTarget_of_thirdTarget {n : ℕ}
    (outer first second : Fin n) (insideTail outsideTail : SignedWord n)
    (hfirstSecond : first ≠ second) (hsecondOuter : second ≠ outer)
    (hsecondInside : second ∉ insideTail.map edgeOfDart)
    (hsecondOutside : second ∉ outsideTail.map edgeOfDart)
    (validSource : (Dyck.target first [.pos second] [.pos outer]
      (SignedDart.neg second :: insideTail ++ SignedDart.neg outer :: outsideTail)).IsSurfaceValid) :
    ∃ validTarget : (oneFace
        (positiveTargetWord outer first second insideTail outsideTail)).IsSurfaceValid,
      NormalizationEquivalent
        ⟨Dyck.target first [.pos second] [.pos outer]
          (SignedDart.neg second :: insideTail ++ SignedDart.neg outer :: outsideTail),
          validSource⟩
        ⟨oneFace (positiveTargetWord outer first second insideTail outsideTail),
          validTarget⟩ := by
  let fourthU :=
    insideTail ++ SignedDart.neg outer :: outsideTail ++ [SignedDart.pos first]
  let fourthV : SignedWord n := [.pos outer]
  let fourthX : SignedWord n := [.neg first]
  have hthirdTargetRotated :
      (Dyck.target first [.pos second] [.pos outer]
        (SignedDart.neg second :: insideTail ++ SignedDart.neg outer :: outsideTail)
        ).boundary 0 |>.IsRotated
        ((Dyck.negativeSource second fourthU fourthV fourthX).boundary 0) := by
    simpa [fourthU, fourthV, fourthX, Dyck.target, Dyck.negativeSource,
      oneFace_boundary_zero, List.cons_append, List.append_assoc] using
      (List.isRotated_append
        (l := [SignedDart.pos second, SignedDart.neg first])
        (l' := [SignedDart.neg second] ++ insideTail ++ [SignedDart.neg outer] ++
          outsideTail ++ [SignedDart.pos first, SignedDart.pos outer]))
  let thirdTargetRotation := oneFaceSignedIsoOfIsRotated hthirdTargetRotated
  let validFourthSource :
      (Dyck.negativeSource second fourthU fourthV fourthX).IsSurfaceValid :=
    thirdTargetRotation.isSurfaceValid validSource
  have hfourthU : second ∉ fourthU.map edgeOfDart := by
    simp [fourthU, hsecondInside, hsecondOuter, hsecondOutside, hfirstSecond.symm]
  have hfourthV : second ∉ fourthV.map edgeOfDart := by
    simp [fourthV, hsecondOuter]
  have hfourthX : second ∉ fourthX.map edgeOfDart := by
    simp [fourthX, hfirstSecond.symm]
  let validFourthTarget :=
    Dyck.negativeTarget_isSurfaceValid second fourthU fourthV fourthX validFourthSource
  have hfourth := Dyck.negativeNormalizationEquivalent second fourthU fourthV fourthX
    hfourthU hfourthV hfourthX validFourthSource validFourthTarget
  have htargetRotated :
      (Dyck.negativeTarget second fourthU fourthV fourthX).boundary 0 |>.IsRotated
        (positiveTargetWord outer first second insideTail outsideTail) := by
    simpa [fourthU, fourthV, fourthX, positiveTargetWord, Dyck.negativeTarget,
      oneFace_boundary_zero, List.cons_append, List.append_assoc] using
      (List.isRotated_append
        (l := insideTail ++ SignedDart.neg outer :: outsideTail)
        (l' := [SignedDart.pos first, SignedDart.pos second, SignedDart.neg first,
          SignedDart.neg second, SignedDart.pos outer]))
  let targetRotation := oneFaceSignedIsoOfIsRotated htargetRotated
  let validTarget : (oneFace
      (positiveTargetWord outer first second insideTail outsideTail)).IsSurfaceValid :=
    targetRotation.isSurfaceValid validFourthTarget
  exact ⟨validTarget, (NormalizationEquivalent.ofSignedIso thirdTargetRotation).trans
    (hfourth.trans (NormalizationEquivalent.ofSignedIso targetRotation))⟩
theorem exists_positiveNormalizationEquivalent {n : ℕ}
    (outer first second : Fin n)
    (insideTail outsideTail : SignedWord n)
    (hfirstSecond : first ≠ second)
    (hfirstOuter : first ≠ outer)
    (hsecondOuter : second ≠ outer)
    (hfirstInside :
      first ∉ insideTail.map edgeOfDart)
    (hfirstOutside :
      first ∉ outsideTail.map edgeOfDart)
    (hsecondInside :
      second ∉ insideTail.map edgeOfDart)
    (hsecondOutside :
      second ∉ outsideTail.map edgeOfDart)
    (validSource :
      (oneFace
        (positiveSourceWord outer first second
          insideTail outsideTail)).IsSurfaceValid) :
    ∃ validTarget :
        (oneFace
          (positiveTargetWord outer first second
            insideTail outsideTail)).IsSurfaceValid,
      NormalizationEquivalent
        ⟨oneFace
          (positiveSourceWord outer first second
            insideTail outsideTail),
          validSource⟩
        ⟨oneFace
          (positiveTargetWord outer first second
            insideTail outsideTail),
          validTarget⟩ := by
  let firstU :=
    SignedDart.neg second ::
      insideTail ++
      SignedDart.neg outer :: outsideTail
  let firstV : SignedWord n :=
    [.pos outer]
  let firstX : SignedWord n :=
    [.pos second]
  have hsourceRotated :
      (positiveSourceWord outer first second
        insideTail outsideTail).IsRotated
        ((Dyck.negativeSource first
          firstU firstV firstX).boundary 0) := by
    simpa [positiveSourceWord, firstU, firstV, firstX,
      Dyck.negativeSource, oneFace_boundary_zero,
      List.cons_append, List.append_assoc] using
      (List.isRotated_append
        (l :=
          [SignedDart.pos outer,
            SignedDart.pos first,
            SignedDart.pos second])
        (l' :=
          [SignedDart.neg first,
            SignedDart.neg second] ++
          insideTail ++
          SignedDart.neg outer :: outsideTail))
  let sourceRotation :=
    oneFaceSignedIsoOfIsRotated hsourceRotated
  let validFirstSource :
      (Dyck.negativeSource first
        firstU firstV firstX).IsSurfaceValid :=
    sourceRotation.isSurfaceValid validSource
  have hfirstU :
      first ∉ firstU.map edgeOfDart := by
    simp [firstU, hfirstSecond,
      hfirstInside, hfirstOuter, hfirstOutside]
  have hfirstV :
      first ∉ firstV.map edgeOfDart := by
    simp [firstV, hfirstOuter]
  have hfirstX :
      first ∉ firstX.map edgeOfDart := by
    simp [firstX, hfirstSecond]
  let validFirstTarget :=
    Dyck.negativeTarget_isSurfaceValid first
      firstU firstV firstX validFirstSource
  have hfirst :=
    Dyck.negativeNormalizationEquivalent first
      firstU firstV firstX
      hfirstU hfirstV hfirstX
      validFirstSource validFirstTarget
  let secondU : SignedWord n :=
    [.neg first]
  let secondV : SignedWord n :=
    [.pos outer]
  let secondX :=
    insideTail ++
      SignedDart.neg outer ::
      outsideTail ++ [SignedDart.pos first]
  have hfirstTargetRotated :
      (Dyck.negativeTarget first
        firstU firstV firstX).boundary 0 |>.IsRotated
        ((Dyck.source second
          secondU secondV secondX).boundary 0) := by
    simpa [firstU, firstV, firstX,
      secondU, secondV, secondX,
      Dyck.negativeTarget, Dyck.source,
      oneFace_boundary_zero,
      List.cons_append, List.append_assoc] using
      (List.isRotated_append
        (l :=
          firstU ++ [SignedDart.pos first])
        (l' :=
          [SignedDart.pos second,
            SignedDart.neg first,
            SignedDart.pos outer]))
  let firstTargetRotation :=
    oneFaceSignedIsoOfIsRotated
      hfirstTargetRotated
  let validSecondSource :
      (Dyck.source second
        secondU secondV secondX).IsSurfaceValid :=
    firstTargetRotation.isSurfaceValid validFirstTarget
  have hsecondU :
      second ∉ secondU.map edgeOfDart := by
    simp [secondU, hfirstSecond.symm]
  have hsecondV :
      second ∉ secondV.map edgeOfDart := by
    simp [secondV, hsecondOuter]
  have hsecondX :
      second ∉ secondX.map edgeOfDart := by
    simp [secondX, hsecondInside, hsecondOuter,
      hsecondOutside, hfirstSecond.symm]
  let validSecondTarget :=
    Dyck.target_isSurfaceValid second
      secondU secondV secondX validSecondSource
  have hsecond :=
    Dyck.normalizationEquivalent second
      secondU secondV secondX
      hsecondU hsecondV hsecondX
      validSecondSource validSecondTarget
  let thirdU : SignedWord n :=
    [.pos second]
  let thirdV : SignedWord n :=
    [.pos outer]
  let thirdX :=
    SignedDart.neg second ::
      insideTail ++
      SignedDart.neg outer :: outsideTail
  have hsecondTargetRotated :
      (Dyck.target second
        secondU secondV secondX).boundary 0 |>.IsRotated
        ((Dyck.source first
          thirdU thirdV thirdX).boundary 0) := by
    simpa [secondU, secondV, secondX,
      thirdU, thirdV, thirdX,
      Dyck.target, Dyck.source,
      oneFace_boundary_zero,
      List.cons_append, List.append_assoc] using
      (List.isRotated_append
        (l :=
          [SignedDart.neg first,
            SignedDart.neg second] ++
          insideTail ++
          SignedDart.neg outer :: outsideTail)
        (l' :=
          [SignedDart.pos first,
            SignedDart.pos second,
            SignedDart.pos outer]))
  let secondTargetRotation :=
    oneFaceSignedIsoOfIsRotated
      hsecondTargetRotated
  let validThirdSource :
      (Dyck.source first
        thirdU thirdV thirdX).IsSurfaceValid :=
    secondTargetRotation.isSurfaceValid validSecondTarget
  have hthirdU :
      first ∉ thirdU.map edgeOfDart := by
    simp [thirdU, hfirstSecond]
  have hthirdV :
      first ∉ thirdV.map edgeOfDart := by
    simp [thirdV, hfirstOuter]
  have hthirdX :
      first ∉ thirdX.map edgeOfDart := by
    simp [thirdX, hfirstSecond, hfirstInside,
      hfirstOuter, hfirstOutside]
  let validThirdTarget :=
    Dyck.target_isSurfaceValid first
      thirdU thirdV thirdX validThirdSource
  have hthird :=
    Dyck.normalizationEquivalent first
      thirdU thirdV thirdX
      hthirdU hthirdV hthirdX
      validThirdSource validThirdTarget
  let finalWitness := exists_positiveTarget_of_thirdTarget outer first second
    insideTail outsideTail hfirstSecond hsecondOuter hsecondInside hsecondOutside validThirdTarget
  let validTarget := Classical.choose finalWitness
  have hfinal := Classical.choose_spec finalWitness
  exact ⟨validTarget, (NormalizationEquivalent.ofSignedIso sourceRotation).trans
    (hfirst.trans ((NormalizationEquivalent.ofSignedIso firstTargetRotation).trans
      (hsecond.trans ((NormalizationEquivalent.ofSignedIso secondTargetRotation).trans
        (hthird.trans hfinal)))))⟩
theorem exists_normalizationEquivalent {n : ℕ}
    (outer first second : Fin n)
    (outerNegative : Bool)
    (insideTail outsideTail : SignedWord n)
    (hfirstSecond : first ≠ second)
    (hfirstOuter : first ≠ outer)
    (hsecondOuter : second ≠ outer)
    (hfirstInside :
      first ∉ insideTail.map edgeOfDart)
    (hfirstOutside :
      first ∉ outsideTail.map edgeOfDart)
    (hsecondInside :
      second ∉ insideTail.map edgeOfDart)
    (hsecondOutside :
      second ∉ outsideTail.map edgeOfDart)
    (houterInside :
      outer ∉ insideTail.map edgeOfDart)
    (houterOutside :
      outer ∉ outsideTail.map edgeOfDart)
    (validSource :
      (oneFace
        (sourceWord outer first second
          outerNegative insideTail outsideTail)).IsSurfaceValid) :
    ∃ validTarget :
        (oneFace
          (targetWord outer first second
            outerNegative insideTail outsideTail)).IsSurfaceValid,
      NormalizationEquivalent
        ⟨oneFace
          (sourceWord outer first second
            outerNegative insideTail outsideTail),
          validSource⟩
        ⟨oneFace
          (targetWord outer first second
            outerNegative insideTail outsideTail),
          validTarget⟩ := by
  cases outerNegative with
  | false =>
    simpa [sourceWord, targetWord] using
      (exists_positiveNormalizationEquivalent
        outer first second insideTail outsideTail
        hfirstSecond hfirstOuter hsecondOuter
        hfirstInside hfirstOutside
        hsecondInside hsecondOutside validSource)
  | true =>
    let sourceIso :=
      negativeSourceSignedIso outer first second
        insideTail outsideTail
        hfirstOuter hsecondOuter
        houterInside houterOutside
    let validPositiveSource :
        (oneFace
          (positiveSourceWord outer first second
            insideTail outsideTail)).IsSurfaceValid :=
      sourceIso.isSurfaceValid (by
        simpa [sourceWord] using validSource)
    let positiveWitness :=
      exists_positiveNormalizationEquivalent
        outer first second insideTail outsideTail
        hfirstSecond hfirstOuter hsecondOuter
        hfirstInside hfirstOutside
        hsecondInside hsecondOutside
        validPositiveSource
    let validPositiveTarget :=
      Classical.choose positiveWitness
    have hpositive :=
      Classical.choose_spec positiveWitness
    let targetIso :=
      negativeTargetSignedIso outer first second
        insideTail outsideTail
        hfirstOuter hsecondOuter
        houterInside houterOutside
    let validTarget :
        (oneFace
          (negativeTargetWord outer first second
            insideTail outsideTail)).IsSurfaceValid :=
      targetIso.symm.isSurfaceValid validPositiveTarget
    have result :
        ∃ validNegativeTarget :
            (oneFace
              (negativeTargetWord outer first second
                insideTail outsideTail)).IsSurfaceValid,
          NormalizationEquivalent
            ⟨oneFace
              (negativeSourceWord outer first second
                insideTail outsideTail),
              (by
                simpa [sourceWord] using validSource)⟩
            ⟨oneFace
              (negativeTargetWord outer first second
                insideTail outsideTail),
              validNegativeTarget⟩ :=
      ⟨validTarget,
        (NormalizationEquivalent.ofSignedIso sourceIso).trans
          (hpositive.trans
            (NormalizationEquivalent.ofSignedIso
              targetIso).symm)⟩
    simpa [sourceWord, targetWord] using result
end HandleBlockCommute
namespace BoundaryPairContraction
def sourceWord {n : ℕ}
    (first second : Fin (n + 1))
    (firstNegative secondNegative : Bool)
    (tail : SignedWord (n + 1)) :
    SignedWord (n + 1) :=
  [dart first firstNegative,
    dart second secondNegative] ++ tail
def targetWord {n : ℕ}
    (first second : Fin (n + 1))
    (hfirstSecond : first ≠ second)
    (tail : SignedWord (n + 1)) :
    SignedWord n :=
  .pos (Cancellation.lowerEdge second first
      hfirstSecond) ::
    Cancellation.lowerTail second tail
theorem expandWord_avoiding {n : ℕ}
    (edge : Fin n)
    (word : SignedWord n)
    (hedge : edge ∉ word.map edgeOfDart) :
    P1.expandWord edge word =
      P2.retainWord word := by
  induction word with
  | nil =>
      rfl
  | cons head tail ih =>
      have hhead : edgeOfDart head ≠ edge := by
        intro heq
        apply hedge
        simp [heq]
      have htail :
          edge ∉ tail.map edgeOfDart := by
        intro hmem
        exact hedge (by simp [hmem])
      rw [P1.expandWord_cons, ih htail]
      cases head with
      | pos old =>
          have hold : old ≠ edge := by
            simpa using hhead
          rw [P1.expandDart_pos_of_ne hold]
          rfl
      | neg old =>
          have hold : old ≠ edge := by
            simpa using hhead
          rw [P1.expandDart_neg_of_ne hold]
          rfl
def sourceSignSignedIso {n : ℕ}
    (first second : Fin (n + 1))
    (firstNegative secondNegative : Bool)
    (tail : SignedWord (n + 1))
    (hfirstSecond : first ≠ second)
    (hfirstTail :
      first ∉ tail.map edgeOfDart)
    (hsecondTail :
      second ∉ tail.map edgeOfDart) :
    SignedPresentationIso
      (oneFace
        (sourceWord first second
          firstNegative secondNegative tail))
      (oneFace
        (sourceWord first second false false tail)) where
  edgeRelabeling :=
    CrosscapBlockCommute.orientationRelabeling
      first second firstNegative secondNegative
  faceEquiv := Equiv.refl _
  boundary_rotated := by
    intro face
    rw [oneFace_boundary, oneFace_boundary]
    simp only [sourceWord, List.map_append,
      List.map_cons]
    rw [
      CrosscapBlockCommute.orientationRelabeling_word
        first second firstNegative secondNegative
        tail hfirstTail hsecondTail,
      CrosscapBlockCommute.orientationRelabeling_mapDart_outer
        first second firstNegative secondNegative,
      CrosscapBlockCommute.orientationRelabeling_mapDart_carrier
        first second firstNegative secondNegative
        hfirstSecond.symm]
    exact List.IsRotated.refl _
def positiveSourceSignedIso {n : ℕ}
    (first second : Fin (n + 1))
    (tail : SignedWord (n + 1))
    (hfirstSecond : first ≠ second)
    (hfirstTail :
      first ∉ tail.map edgeOfDart)
    (hsecondTail :
      second ∉ tail.map edgeOfDart) :
    SignedPresentationIso
      (oneFace
        (sourceWord first second false false tail))
      (P1.expand
        (oneFace
          (targetWord first second
            hfirstSecond tail))
        (Cancellation.lowerEdge second first
          hfirstSecond)) where
  edgeRelabeling :=
    EdgeRelabeling.ofEquiv
      (Cancellation.moveToLast second)
  faceEquiv :=
    P1.faceEquiv
      (oneFace
        (targetWord first second
          hfirstSecond tail))
      (Cancellation.lowerEdge second first
        hfirstSecond)
  boundary_rotated := by
    intro face
    let loweredFirst :=
      Cancellation.lowerEdge second first
        hfirstSecond
    have hloweredFirstTail :
        loweredFirst ∉
          (Cancellation.lowerTail second tail).map
            edgeOfDart := by
      intro hmem
      have hrestored :
          first ∈ tail.map edgeOfDart := by
        rw [← Cancellation.restoreEdges_lowerTail
          second tail hsecondTail]
        exact List.mem_map.mpr
          ⟨loweredFirst, hmem,
            Cancellation.restoreEdge_lowerEdge
              second first hfirstSecond⟩
      exact hfirstTail hrestored
    have hfirstMove :
        Cancellation.moveToLast second first =
          loweredFirst.castSucc :=
      (Cancellation.castSucc_lowerEdge
        second first hfirstSecond).symm
    have hsecondMove :
        Cancellation.moveToLast second second =
          P1.freshEdge n := by
      simp [Cancellation.moveToLast,
        P1.freshEdge]
    erw [oneFace_boundary,
      P1.expand_boundary (oneFace (targetWord first second hfirstSecond tail))
        (Cancellation.lowerEdge second first hfirstSecond) face,
      oneFace_boundary]
    erw [EdgeRelabeling.map_mapDart_ofEquiv]
    simp only [sourceWord, targetWord,
      List.map_append, List.map_cons,
      List.map_nil, P1.expandWord_cons,
      P1.expandDart_pos_self]
    rw [expandWord_avoiding loweredFirst
        (Cancellation.lowerTail second tail)
        hloweredFirstTail,
      Cancellation.retainWord_lowerTail
        second tail hsecondTail]
    change
      ([SignedDart.pos
          (Cancellation.moveToLast second first),
        SignedDart.pos
          (Cancellation.moveToLast second second)] ++
        Cancellation.renamedTail second tail).IsRotated
      ([SignedDart.pos (P1.firstSubedge loweredFirst),
        SignedDart.pos (P1.freshEdge n)] ++
        Cancellation.renamedTail second tail)
    rw [hfirstMove, hsecondMove]
    exact List.IsRotated.refl _
theorem exists_normalizationEquivalent {n : ℕ}
    (first second : Fin (n + 1))
    (firstNegative secondNegative : Bool)
    (tail : SignedWord (n + 1))
    (hfirstSecond : first ≠ second)
    (hfirstTail :
      first ∉ tail.map edgeOfDart)
    (hsecondTail :
      second ∉ tail.map edgeOfDart)
    (validSource :
      (oneFace
        (sourceWord first second
          firstNegative secondNegative
          tail)).IsSurfaceValid) :
    ∃ validTarget :
        (oneFace
          (targetWord first second
            hfirstSecond tail)).IsSurfaceValid,
      NormalizationEquivalent
        ⟨oneFace
          (sourceWord first second
            firstNegative secondNegative tail),
          validSource⟩
        ⟨oneFace
          (targetWord first second
            hfirstSecond tail),
          validTarget⟩ := by
  let signIso :=
    sourceSignSignedIso first second
      firstNegative secondNegative tail
      hfirstSecond hfirstTail hsecondTail
  let validPositiveSource :
      (oneFace
        (sourceWord first second false false
          tail)).IsSurfaceValid :=
    signIso.isSurfaceValid validSource
  let expansionIso :=
    positiveSourceSignedIso first second tail
      hfirstSecond hfirstTail hsecondTail
  let validExpansion :
      (P1.expand
        (oneFace
          (targetWord first second
            hfirstSecond tail))
        (Cancellation.lowerEdge second first
          hfirstSecond)).IsSurfaceValid :=
    expansionIso.isSurfaceValid validPositiveSource
  let validTarget :
      (oneFace
        (targetWord first second
          hfirstSecond tail)).IsSurfaceValid :=
    isSurfaceValid_of_p1Expand _ _ validExpansion
  have hsign :
      NormalizationEquivalent
        ⟨oneFace
          (sourceWord first second
            firstNegative secondNegative tail),
          validSource⟩
        ⟨oneFace
          (sourceWord first second false false tail),
          validPositiveSource⟩ :=
    NormalizationEquivalent.ofSignedIso signIso
  have hexpansion :
      NormalizationEquivalent
        ⟨oneFace
          (sourceWord first second false false tail),
          validPositiveSource⟩
        ⟨P1.expand
          (oneFace
            (targetWord first second
              hfirstSecond tail))
          (Cancellation.lowerEdge second first
            hfirstSecond),
          validExpansion⟩ :=
    NormalizationEquivalent.ofSignedIso expansionIso
  have hcontraction :
      NormalizationEquivalent
        ⟨P1.expand
          (oneFace
            (targetWord first second
              hfirstSecond tail))
          (Cancellation.lowerEdge second first
            hfirstSecond),
          validExpansion⟩
        ⟨oneFace
          (targetWord first second
            hfirstSecond tail),
          validTarget⟩ := by
    simpa only using
      (P1.contractionNormalizationEquivalent
        (oneFace
          (targetWord first second
            hfirstSecond tail))
        (Cancellation.lowerEdge second first
          hfirstSecond)
        validTarget)
  exact
    ⟨validTarget,
      hsign.trans
        (hexpansion.trans hcontraction)⟩
end BoundaryPairContraction
namespace BoundaryEnvelope
end BoundaryEnvelope
inductive ProtectedAtom (n : ℕ)
  | boundary (hole : Fin n) (negative : Bool)
  | completed (block : CompletedBlock n)
namespace ProtectedAtom
def word {n : ℕ} : ProtectedAtom n →
    SignedWord n
  | .boundary hole negative =>
      [dart hole negative]
  | .completed block =>
      block.word
def names {n : ℕ} : ProtectedAtom n → List (Fin n)
  | .boundary hole _ => [hole]
  | .completed block => block.names
def sequenceWord {n : ℕ} (atoms : List (ProtectedAtom n)) :
    SignedWord n :=
  (atoms.map word).flatten
def sequenceNames {n : ℕ} (atoms : List (ProtectedAtom n)) :
    List (Fin n) :=
  (atoms.map names).flatten
end ProtectedAtom
inductive ReductionToken (n : ℕ)
  | residual (dart : SignedDart (Fin n))
  | extracted (block : ExtractedBlock n)
  | completed (block : CompletedBlock n)
abbrev MarkedWord (n : ℕ) := List (ReductionToken n)
namespace ReductionToken
def ofProtectedAtom {n : ℕ} :
    ProtectedAtom n → ReductionToken n
  | .boundary hole negative =>
      .extracted (.boundary hole negative)
  | .completed block =>
      .completed block
def rawBoundaryCount {n : ℕ} :
    MarkedWord n → ℕ
  | [] => 0
  | .extracted (.boundary _ _) :: tokens =>
      1 + rawBoundaryCount tokens
  | _ :: tokens =>
      rawBoundaryCount tokens
@[simp]
theorem rawBoundaryCount_append {n : ℕ}
    (left right : MarkedWord n) :
    rawBoundaryCount (left ++ right) =
      rawBoundaryCount left + rawBoundaryCount right := by
  induction left with
  | nil =>
      simp [rawBoundaryCount]
  | cons token tokens ih =>
      cases token with
      | residual =>
          simpa [rawBoundaryCount] using ih
      | extracted block =>
          cases block <;>
            simp [rawBoundaryCount, ih] ;
            omega
      | completed =>
          simpa [rawBoundaryCount] using ih
def word {n : ℕ} : ReductionToken n →
    SignedWord n
  | .residual dart => [dart]
  | .extracted block => block.word
  | .completed block => block.word
def residualWord {n : ℕ} : ReductionToken n →
    SignedWord n
  | .residual dart => [dart]
  | .extracted _ => []
  | .completed _ => []
def extractedEdges {n : ℕ} : ReductionToken n → List (Fin n)
  | .residual _ => []
  | .extracted block => block.edges
  | .completed block => block.edges
def extractedNames {n : ℕ} : ReductionToken n → List (Fin n)
  | .residual _ => []
  | .extracted block => block.edges
  | .completed block => block.names
@[simp]
theorem word_residual {n : ℕ} (dart : SignedDart (Fin n)) :
    word (.residual dart) = [dart] :=
  rfl
@[simp]
theorem word_extracted {n : ℕ} (block : ExtractedBlock n) :
    word (.extracted block) = block.word :=
  rfl
@[simp]
theorem word_completed {n : ℕ}
    (block : CompletedBlock n) :
    word (.completed block) = block.word :=
  rfl
@[simp]
theorem residualWord_residual {n : ℕ}
    (dart : SignedDart (Fin n)) :
    residualWord (.residual dart) = [dart] :=
  rfl
@[simp]
theorem residualWord_extracted {n : ℕ}
    (block : ExtractedBlock n) :
    residualWord (.extracted block) = [] :=
  rfl
@[simp]
theorem residualWord_completed {n : ℕ}
    (block : CompletedBlock n) :
    residualWord (.completed block) = [] :=
  rfl
@[simp]
theorem extractedEdges_residual {n : ℕ}
    (dart : SignedDart (Fin n)) :
    extractedEdges (.residual dart) = [] :=
  rfl
@[simp]
theorem extractedEdges_extracted {n : ℕ}
    (block : ExtractedBlock n) :
    extractedEdges (.extracted block) = block.edges :=
  rfl
@[simp]
theorem extractedEdges_completed {n : ℕ}
    (block : CompletedBlock n) :
    extractedEdges (.completed block) =
      block.edges :=
  rfl
@[simp]
theorem extractedNames_residual {n : ℕ}
    (dart : SignedDart (Fin n)) :
    extractedNames (.residual dart) = [] :=
  rfl
@[simp]
theorem extractedNames_extracted {n : ℕ}
    (block : ExtractedBlock n) :
    extractedNames (.extracted block) = block.edges :=
  rfl
@[simp]
theorem extractedNames_completed {n : ℕ}
    (block : CompletedBlock n) :
    extractedNames (.completed block) = block.names :=
  rfl
@[simp]
theorem mem_extractedNames_iff_mem_extractedEdges {n : ℕ}
    (token : ReductionToken n) (a : Fin n) :
    a ∈ token.extractedNames ↔ a ∈ token.extractedEdges := by
  cases token with
  | residual => simp
  | extracted => rfl
  | completed block =>
      exact CompletedBlock.mem_names_iff_mem_edges block a
def IsClassified {n : ℕ} : ReductionToken n → Prop
  | .residual _ => True
  | .extracted (.boundary _ _) => True
  | .extracted _ => False
  | .completed _ => True
def AllClassified {n : ℕ}
    (tokens : MarkedWord n) : Prop :=
  ∀ token ∈ tokens, token.IsClassified
@[simp]
theorem word_ofProtectedAtom {n : ℕ}
    (atom : ProtectedAtom n) :
    word (ofProtectedAtom atom) = atom.word := by
  cases atom <;> rfl
@[simp]
theorem extractedNames_ofProtectedAtom {n : ℕ}
    (atom : ProtectedAtom n) :
    extractedNames (ofProtectedAtom atom) = atom.names := by
  cases atom <;> rfl
theorem AllClassified.of_isRotated {n : ℕ}
    {tokens target : MarkedWord n}
    (classified : AllClassified tokens)
    (rotated : tokens.IsRotated target) :
    AllClassified target := by
  intro token htoken
  exact classified token
    (rotated.perm.mem_iff.mpr htoken)
theorem AllClassified.of_perm {n : ℕ}
    {tokens target : MarkedWord n}
    (classified : AllClassified tokens)
    (permuted : tokens.Perm target) :
    AllClassified target := by
  intro token htoken
  exact classified token
    (permuted.mem_iff.mpr htoken)
theorem AllClassified.append {n : ℕ}
    {left right : MarkedWord n}
    (leftClassified : AllClassified left)
    (rightClassified : AllClassified right) :
    AllClassified (left ++ right) := by
  intro token htoken
  rcases List.mem_append.mp htoken with hleft | hright
  · exact leftClassified token hleft
  · exact rightClassified token hright
@[simp]
theorem allClassified_cons {n : ℕ}
    (token : ReductionToken n)
    (tokens : MarkedWord n) :
    AllClassified (token :: tokens) ↔
      token.IsClassified ∧ AllClassified tokens := by
  simp [AllClassified]
def inverse {n : ℕ} : ReductionToken n → ReductionToken n
  | .residual dart => .residual dart.flip
  | .extracted block => .extracted block.inverse
  | .completed block =>
      .completed block.inverse
theorem IsClassified.inverse {n : ℕ}
    {token : ReductionToken n}
    (classified : token.IsClassified) :
    token.inverse.IsClassified := by
  cases token with
  | residual =>
      trivial
  | extracted block =>
      cases block with
      | boundary =>
          trivial
      | crosscap =>
          exact classified.elim
      | handle =>
          exact classified.elim
  | completed =>
      trivial
@[simp]
theorem word_inverse {n : ℕ} (token : ReductionToken n) :
    token.inverse.word = inverseWord token.word := by
  cases token with
  | residual dart =>
      cases dart <;> rfl
  | extracted block =>
      exact ExtractedBlock.word_inverse block
  | completed block =>
      exact CompletedBlock.word_inverse block
@[simp]
theorem residualWord_inverse {n : ℕ}
    (token : ReductionToken n) :
    token.inverse.residualWord =
      inverseWord token.residualWord := by
  cases token with
  | residual dart =>
      cases dart <;> rfl
  | extracted =>
      rfl
  | completed =>
      rfl
@[simp]
theorem extractedEdges_inverse {n : ℕ}
    (token : ReductionToken n) :
    token.inverse.extractedEdges =
      token.extractedEdges.reverse := by
  cases token with
  | residual =>
      rfl
  | extracted block =>
      exact ExtractedBlock.edges_inverse block
  | completed block =>
      exact CompletedBlock.edges_inverse block
theorem extractedNames_inverse_perm {n : ℕ}
    (token : ReductionToken n) :
    token.inverse.extractedNames.Perm
      token.extractedNames := by
  cases token with
  | residual =>
      simp [inverse, extractedNames]
  | extracted block =>
      simp [inverse, extractedNames,
        ExtractedBlock.edges_inverse]
  | completed block =>
      exact CompletedBlock.names_inverse_perm block
def lowerAvoiding {n : ℕ} (a : Fin (n + 1))
    (token : ReductionToken (n + 1))
    (ha : a ∉ token.word.map edgeOfDart) :
    ReductionToken n :=
  match token with
  | .residual d =>
      .residual
        (Cancellation.lowerDart a d (by
          intro hedge
          apply ha
          simp [hedge]))
  | .extracted block =>
      .extracted
        (block.lowerAvoiding a (by
          intro hblock
          apply ha
          exact
            (ExtractedBlock.mem_map_edgeOfDart_word_iff
              block a).mpr hblock))
  | .completed block =>
      .completed
        (block.lowerAvoiding a (by
          intro hblock
          apply ha
          exact
            (CompletedBlock.mem_map_edgeOfDart_word_iff
              block a).mpr hblock))
theorem lowerAvoiding_residual_dart {n : ℕ}
    (a e : Fin (n + 1)) (negative : Bool)
    (ha :
      a ∉
        (ReductionToken.word
          (.residual (dart e negative))).map edgeOfDart) :
    ReductionToken.lowerAvoiding a
        (.residual (dart e negative)) ha =
      .residual
        (dart
          (Cancellation.lowerEdge a e (by
            intro heq
            apply ha
            simp [heq]))
          negative) := by
  cases negative <;> rfl
theorem word_lowerAvoiding {n : ℕ}
    (a : Fin (n + 1))
    (token : ReductionToken (n + 1))
    (ha : a ∉ token.word.map edgeOfDart) :
    (token.lowerAvoiding a ha).word =
      Cancellation.lowerTail a token.word := by
  cases token with
  | residual d =>
      simpa only [lowerAvoiding, word,
        Cancellation.lowerWordAvoiding] using
        Cancellation.lowerWordAvoiding_eq_lowerTail
          a [d] ha
  | extracted block =>
      exact ExtractedBlock.word_lowerAvoiding a block _
  | completed block =>
      exact CompletedBlock.word_lowerAvoiding a block _
theorem IsClassified.lowerAvoiding {n : ℕ}
    (a : Fin (n + 1))
    {token : ReductionToken (n + 1)}
    (classified : token.IsClassified)
    (ha : a ∉ token.word.map edgeOfDart) :
    (token.lowerAvoiding a ha).IsClassified := by
  cases token with
  | residual =>
      trivial
  | extracted block =>
      cases block with
      | boundary =>
          trivial
      | crosscap =>
          exact classified.elim
      | handle =>
          exact classified.elim
  | completed =>
      trivial
theorem residualEdges_lowerAvoiding_map_restoreEdge {n : ℕ}
    (a : Fin (n + 1))
    (token : ReductionToken (n + 1))
    (ha : a ∉ token.word.map edgeOfDart) :
    ((token.lowerAvoiding a ha).residualWord.map
        edgeOfDart).map (Cancellation.restoreEdge a) =
      token.residualWord.map edgeOfDart := by
  cases token with
  | residual d =>
      change
        [Cancellation.restoreEdge a
          (edgeOfDart
            (Cancellation.lowerDart a d _))] =
          [edgeOfDart d]
      rw [Cancellation.restoreEdge_edgeOfDart_lowerDart]
  | extracted =>
      rfl
  | completed =>
      rfl
theorem extractedEdges_lowerAvoiding_map_restoreEdge {n : ℕ}
    (a : Fin (n + 1))
    (token : ReductionToken (n + 1))
    (ha : a ∉ token.word.map edgeOfDart) :
    (token.lowerAvoiding a ha).extractedEdges.map
        (Cancellation.restoreEdge a) =
      token.extractedEdges := by
  cases token with
  | residual =>
      rfl
  | extracted block =>
      exact
        ExtractedBlock.edges_lowerAvoiding_map_restoreEdge
          a block _
  | completed block =>
      exact
        CompletedBlock.edges_lowerAvoiding_map_restoreEdge
          a block _
theorem extractedNames_lowerAvoiding_map_restoreEdge {n : ℕ}
    (a : Fin (n + 1))
    (token : ReductionToken (n + 1))
    (ha : a ∉ token.word.map edgeOfDart) :
    (token.lowerAvoiding a ha).extractedNames.map
        (Cancellation.restoreEdge a) =
      token.extractedNames := by
  cases token with
  | residual =>
      rfl
  | extracted block =>
      exact
        ExtractedBlock.edges_lowerAvoiding_map_restoreEdge
          a block _
  | completed block =>
      exact
        CompletedBlock.names_lowerAvoiding_map_restoreEdge
          a block _
def expand {n : ℕ} (tokens : MarkedWord n) :
    SignedWord n :=
  (tokens.map word).flatten
def residualDarts {n : ℕ} (tokens : MarkedWord n) :
    SignedWord n :=
  (tokens.map residualWord).flatten
def protectedEdges {n : ℕ} (tokens : MarkedWord n) :
    List (Fin n) :=
  (tokens.map extractedEdges).flatten
def protectedNames {n : ℕ} (tokens : MarkedWord n) :
    List (Fin n) :=
  (tokens.map extractedNames).flatten
def IsSeparated {n : ℕ} (tokens : MarkedWord n) : Prop :=
  ((residualDarts tokens).map edgeOfDart).Disjoint
    (protectedEdges tokens)
def inverseSequence {n : ℕ} (tokens : MarkedWord n) :
    MarkedWord n :=
  (tokens.map inverse).reverse
@[simp]
theorem rawBoundaryCount_inverseSequence {n : ℕ}
    (tokens : MarkedWord n) :
    rawBoundaryCount (inverseSequence tokens) =
      rawBoundaryCount tokens := by
  induction tokens with
  | nil =>
      rfl
  | cons token tokens ih =>
      rw [show inverseSequence (token :: tokens) =
          inverseSequence tokens ++ [token.inverse] by
        simp [inverseSequence]]
      rw [rawBoundaryCount_append, ih]
      cases token with
      | residual =>
          simp [rawBoundaryCount, inverse]
      | extracted block =>
          cases block <;>
            simp [rawBoundaryCount, inverse,
              ExtractedBlock.inverse] ;
            omega
      | completed =>
          simp [rawBoundaryCount, inverse]
def ofWord {n : ℕ} (word : SignedWord n) :
    MarkedWord n :=
  word.map .residual
theorem allClassified_ofWord {n : ℕ}
    (word : SignedWord n) :
    AllClassified (ofWord word) := by
  intro token htoken
  rcases List.mem_map.mp htoken with ⟨dart, _, rfl⟩
  trivial
theorem AllClassified.inverseSequence {n : ℕ}
    {tokens : MarkedWord n}
    (classified : AllClassified tokens) :
    AllClassified (ReductionToken.inverseSequence tokens) := by
  intro token htoken
  rw [ReductionToken.inverseSequence,
    List.mem_reverse] at htoken
  rcases List.mem_map.mp htoken with
    ⟨sourceToken, hsource, rfl⟩
  exact (classified sourceToken hsource).inverse
@[simp]
theorem expand_nil {n : ℕ} :
    expand ([] : MarkedWord n) = [] :=
  rfl
@[simp]
theorem expand_cons {n : ℕ} (token : ReductionToken n)
    (tokens : MarkedWord n) :
    expand (token :: tokens) =
      token.word ++ expand tokens := by
  simp [expand]
@[simp]
theorem expand_append {n : ℕ}
    (left right : MarkedWord n) :
    expand (left ++ right) = expand left ++ expand right := by
  simp [expand]
@[simp]
theorem expand_map_ofProtectedAtom {n : ℕ}
    (atoms : List (ProtectedAtom n)) :
    expand (atoms.map ofProtectedAtom) =
      ProtectedAtom.sequenceWord atoms := by
  induction atoms with
  | nil =>
      rfl
  | cons atom atoms ih =>
      simp [ProtectedAtom.sequenceWord, ih]
@[simp]
theorem residualDarts_nil {n : ℕ} :
    residualDarts ([] : MarkedWord n) = [] :=
  rfl
@[simp]
theorem residualDarts_cons {n : ℕ} (token : ReductionToken n)
    (tokens : MarkedWord n) :
    residualDarts (token :: tokens) =
      token.residualWord ++ residualDarts tokens := by
  simp [residualDarts]
@[simp]
theorem residualDarts_append {n : ℕ}
    (left right : MarkedWord n) :
    residualDarts (left ++ right) =
      residualDarts left ++ residualDarts right := by
  simp [residualDarts]
theorem exists_eq_map_ofProtectedAtom_of_allClassified_of_residualDarts_eq_nil
    {n : ℕ} (tokens : MarkedWord n)
    (classified : AllClassified tokens)
    (residual_nil : residualDarts tokens = []) :
    ∃ atoms : List (ProtectedAtom n),
      tokens = atoms.map ofProtectedAtom := by
  induction tokens with
  | nil =>
      exact ⟨[], rfl⟩
  | cons token tokens ih =>
      have tokenClassified :
          token.IsClassified :=
        classified token (by simp)
      have tailClassified :
          AllClassified tokens := by
        intro tailToken htail
        exact classified tailToken (by simp [htail])
      cases token with
      | residual dart =>
          simp only [residualDarts_cons,
            residualWord_residual,
            List.singleton_append] at residual_nil
          exact (List.cons_ne_nil dart _ residual_nil).elim
      | extracted block =>
          cases block with
          | boundary hole negative =>
              have tailResidual :
                  residualDarts tokens = [] := by
                simpa only [residualDarts_cons,
                  residualWord_extracted,
                  List.nil_append] using residual_nil
              rcases ih tailClassified tailResidual with
                ⟨atoms, rfl⟩
              exact
                ⟨.boundary hole negative :: atoms, rfl⟩
          | crosscap =>
              exact tokenClassified.elim
          | handle =>
              exact tokenClassified.elim
      | completed block =>
          have tailResidual :
              residualDarts tokens = [] := by
            simpa only [residualDarts_cons,
              residualWord_completed,
              List.nil_append] using residual_nil
          rcases ih tailClassified tailResidual with
            ⟨atoms, rfl⟩
          exact ⟨.completed block :: atoms, rfl⟩
noncomputable def terminalAtoms {n : ℕ}
    (tokens : MarkedWord n)
    (classified : AllClassified tokens)
    (residual_nil : residualDarts tokens = []) :
    List (ProtectedAtom n) :=
  Classical.choose
    (exists_eq_map_ofProtectedAtom_of_allClassified_of_residualDarts_eq_nil
      tokens classified residual_nil)
theorem eq_map_terminalAtoms {n : ℕ}
    (tokens : MarkedWord n)
    (classified : AllClassified tokens)
    (residual_nil : residualDarts tokens = []) :
    tokens =
      (terminalAtoms tokens classified residual_nil).map
        ofProtectedAtom :=
  Classical.choose_spec
    (exists_eq_map_ofProtectedAtom_of_allClassified_of_residualDarts_eq_nil
      tokens classified residual_nil)
@[simp]
theorem expand_eq_sequenceWord_terminalAtoms {n : ℕ}
    (tokens : MarkedWord n)
    (classified : AllClassified tokens)
    (residual_nil : residualDarts tokens = []) :
    expand tokens =
      ProtectedAtom.sequenceWord
        (terminalAtoms tokens classified residual_nil) := by
  calc
    expand tokens =
        expand
          ((terminalAtoms tokens classified residual_nil).map
            ofProtectedAtom) :=
      congrArg expand
        (eq_map_terminalAtoms tokens classified residual_nil)
    _ = ProtectedAtom.sequenceWord
          (terminalAtoms tokens classified residual_nil) :=
      expand_map_ofProtectedAtom _
theorem terminalAtoms_ne_nil_of_protectedNames_ne_nil {n : ℕ}
    (tokens : MarkedWord n)
    (classified : AllClassified tokens)
    (residual_nil : residualDarts tokens = [])
    (protected_nonempty : protectedNames tokens ≠ []) :
    terminalAtoms tokens classified residual_nil ≠ [] := by
  intro hatoms
  apply protected_nonempty
  rw [eq_map_terminalAtoms tokens classified residual_nil,
    hatoms]
  rfl
@[simp]
theorem protectedNames_map_ofProtectedAtom {n : ℕ}
    (atoms : List (ProtectedAtom n)) :
    protectedNames (atoms.map ofProtectedAtom) =
      ProtectedAtom.sequenceNames atoms := by
  rw [protectedNames, ProtectedAtom.sequenceNames,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro atom _
  exact extractedNames_ofProtectedAtom atom
@[simp]
theorem protectedEdges_nil {n : ℕ} :
    protectedEdges ([] : MarkedWord n) = [] :=
  rfl
@[simp]
theorem protectedEdges_cons {n : ℕ}
    (token : ReductionToken n)
    (tokens : MarkedWord n) :
    protectedEdges (token :: tokens) =
      token.extractedEdges ++ protectedEdges tokens := by
  simp [protectedEdges]
@[simp]
theorem protectedEdges_append {n : ℕ}
    (left right : MarkedWord n) :
    protectedEdges (left ++ right) =
    protectedEdges left ++ protectedEdges right := by
  simp [protectedEdges]
@[simp]
theorem protectedNames_nil {n : ℕ} :
    protectedNames ([] : MarkedWord n) = [] :=
  rfl
@[simp]
theorem protectedNames_cons {n : ℕ}
    (token : ReductionToken n)
    (tokens : MarkedWord n) :
    protectedNames (token :: tokens) =
      token.extractedNames ++ protectedNames tokens := by
  simp [protectedNames]
@[simp]
theorem protectedNames_append {n : ℕ}
    (left right : MarkedWord n) :
    protectedNames (left ++ right) =
      protectedNames left ++ protectedNames right := by
  simp [protectedNames]
theorem mem_protectedNames_iff_mem_protectedEdges {n : ℕ}
    (tokens : MarkedWord n) (a : Fin n) :
    a ∈ protectedNames tokens ↔
      a ∈ protectedEdges tokens := by
  induction tokens with
  | nil =>
      rfl
  | cons token tokens ih =>
      simp only [protectedNames_cons, protectedEdges_cons,
        List.mem_append]
      rw [mem_extractedNames_iff_mem_extractedEdges, ih]
theorem Cancellation.lowerTail_append {n : ℕ}
    (a : Fin (n + 1))
    (left right : SignedWord (n + 1)) :
    Cancellation.lowerTail a (left ++ right) =
      Cancellation.lowerTail a left ++
        Cancellation.lowerTail a right := by
  simp [Cancellation.lowerTail, Cancellation.renamedTail]
def lowerTokensAvoiding {n : ℕ} (a : Fin (n + 1)) :
    (tokens : MarkedWord (n + 1)) →
      a ∉ (expand tokens).map edgeOfDart →
      MarkedWord n
  | [], _ => []
  | token :: tokens, ha =>
      token.lowerAvoiding a (by
        intro htoken
        apply ha
        simp [htoken]) ::
        lowerTokensAvoiding a tokens (by
          intro htokens
          apply ha
          simp [htokens])
@[simp]
theorem rawBoundaryCount_lowerTokensAvoiding {n : ℕ}
    (a : Fin (n + 1))
    (tokens : MarkedWord (n + 1))
    (ha : a ∉ (expand tokens).map edgeOfDart) :
    rawBoundaryCount (lowerTokensAvoiding a tokens ha) =
      rawBoundaryCount tokens := by
  induction tokens with
  | nil =>
      rfl
  | cons token tokens ih =>
      cases token with
      | residual =>
          simp [lowerTokensAvoiding, lowerAvoiding,
            rawBoundaryCount, ih]
      | extracted block =>
          cases block <;>
            simp [lowerTokensAvoiding, lowerAvoiding,
              ExtractedBlock.lowerAvoiding,
              rawBoundaryCount, ih]
      | completed block =>
          cases block <;>
            simp [lowerTokensAvoiding, lowerAvoiding,
              CompletedBlock.lowerAvoiding,
              rawBoundaryCount, ih]
theorem lowerTokensAvoiding_append {n : ℕ}
    (a : Fin (n + 1))
    (left right : MarkedWord (n + 1))
    (ha : a ∉ (expand (left ++ right)).map edgeOfDart) :
    lowerTokensAvoiding a (left ++ right) ha =
      lowerTokensAvoiding a left (by
        intro hleft
        apply ha
        simp [hleft]) ++
      lowerTokensAvoiding a right (by
        intro hright
        apply ha
        simp [hright]) := by
  induction left with
  | nil =>
      rfl
  | cons token left ih =>
      change
        token.lowerAvoiding a _ ::
            lowerTokensAvoiding a (left ++ right) _ =
          token.lowerAvoiding a _ ::
            (lowerTokensAvoiding a left _ ++
              lowerTokensAvoiding a right _)
      congr 1
      exact ih _
@[simp]
theorem length_lowerTokensAvoiding {n : ℕ}
    (a : Fin (n + 1))
    (tokens : MarkedWord (n + 1))
    (ha : a ∉ (expand tokens).map edgeOfDart) :
    (lowerTokensAvoiding a tokens ha).length =
      tokens.length := by
  induction tokens with
  | nil =>
      rfl
  | cons token tokens ih =>
      change
        (token.lowerAvoiding a _ ::
          lowerTokensAvoiding a tokens _).length =
            (token :: tokens).length
      simpa only [List.length_cons] using
        congrArg Nat.succ (ih _)
theorem AllClassified.lowerTokensAvoiding {n : ℕ}
    (a : Fin (n + 1))
    (tokens : MarkedWord (n + 1))
    (classified : AllClassified tokens)
    (ha : a ∉ (expand tokens).map edgeOfDart) :
    AllClassified
      (ReductionToken.lowerTokensAvoiding a tokens ha) := by
  induction tokens with
  | nil =>
      intro token htoken
      simp [ReductionToken.lowerTokensAvoiding] at htoken
  | cons token tokens ih =>
      change AllClassified
        (token.lowerAvoiding a _ ::
          ReductionToken.lowerTokensAvoiding a tokens _)
      rw [allClassified_cons]
      refine ⟨?_, ?_⟩
      · apply (classified token (by simp)).lowerAvoiding
      · apply ih
        intro sourceToken hsource
        exact classified sourceToken (by simp [hsource])
theorem expand_lowerTokensAvoiding {n : ℕ}
    (a : Fin (n + 1))
    (tokens : MarkedWord (n + 1))
    (ha : a ∉ (expand tokens).map edgeOfDart) :
    expand (lowerTokensAvoiding a tokens ha) =
      Cancellation.lowerTail a (expand tokens) := by
  induction tokens with
  | nil =>
      rfl
  | cons token tokens ih =>
      rw [show
        lowerTokensAvoiding a (token :: tokens) ha =
          token.lowerAvoiding a (by
            intro htoken
            apply ha
            simp [htoken]) ::
          lowerTokensAvoiding a tokens (by
            intro htokens
            apply ha
            simp [htokens]) by rfl]
      rw [expand_cons,
        token.word_lowerAvoiding,
        ih]
      rw [expand_cons,
        Cancellation.lowerTail_append]
theorem residualEdges_lowerTokensAvoiding_map_restoreEdge
    {n : ℕ} (a : Fin (n + 1))
    (tokens : MarkedWord (n + 1))
    (ha : a ∉ (expand tokens).map edgeOfDart) :
    (((residualDarts
      (lowerTokensAvoiding a tokens ha)).map
        edgeOfDart).map (Cancellation.restoreEdge a)) =
      (residualDarts tokens).map edgeOfDart := by
  induction tokens with
  | nil =>
      rfl
  | cons token tokens ih =>
      rw [show
        lowerTokensAvoiding a (token :: tokens) ha =
          token.lowerAvoiding a (by
            intro htoken
            apply ha
            simp [htoken]) ::
          lowerTokensAvoiding a tokens (by
            intro htokens
            apply ha
            simp [htokens]) by rfl]
      simp only [residualDarts_cons, List.map_append]
      rw [token.residualEdges_lowerAvoiding_map_restoreEdge,
        ih]
theorem residualDarts_length_lowerTokensAvoiding {n : ℕ}
    (a : Fin (n + 1))
    (tokens : MarkedWord (n + 1))
    (ha : a ∉ (expand tokens).map edgeOfDart) :
    (residualDarts
      (lowerTokensAvoiding a tokens ha)).length =
        (residualDarts tokens).length := by
  have hrestore :=
    residualEdges_lowerTokensAvoiding_map_restoreEdge
      a tokens ha
  have hlength := congrArg List.length hrestore
  simpa using hlength
theorem protectedEdges_lowerTokensAvoiding_map_restoreEdge
    {n : ℕ} (a : Fin (n + 1))
    (tokens : MarkedWord (n + 1))
    (ha : a ∉ (expand tokens).map edgeOfDart) :
    (protectedEdges
      (lowerTokensAvoiding a tokens ha)).map
        (Cancellation.restoreEdge a) =
      protectedEdges tokens := by
  induction tokens with
  | nil =>
      rfl
  | cons token tokens ih =>
      rw [show
        lowerTokensAvoiding a (token :: tokens) ha =
          token.lowerAvoiding a (by
            intro htoken
            apply ha
            simp [htoken]) ::
          lowerTokensAvoiding a tokens (by
            intro htokens
            apply ha
            simp [htokens]) by rfl]
      simp only [protectedEdges_cons, List.map_append]
      rw [token.extractedEdges_lowerAvoiding_map_restoreEdge,
        ih]
theorem protectedNames_lowerTokensAvoiding_map_restoreEdge
    {n : ℕ} (a : Fin (n + 1))
    (tokens : MarkedWord (n + 1))
    (ha : a ∉ (expand tokens).map edgeOfDart) :
    (protectedNames
      (lowerTokensAvoiding a tokens ha)).map
        (Cancellation.restoreEdge a) =
      protectedNames tokens := by
  induction tokens with
  | nil =>
      rfl
  | cons token tokens ih =>
      rw [show
        lowerTokensAvoiding a (token :: tokens) ha =
          token.lowerAvoiding a (by
            intro htoken
            apply ha
            simp [htoken]) ::
          lowerTokensAvoiding a tokens (by
            intro htokens
            apply ha
            simp [htokens]) by rfl]
      simp only [protectedNames_cons, List.map_append]
      rw [token.extractedNames_lowerAvoiding_map_restoreEdge,
        ih]
theorem IsSeparated.lowerTokensAvoiding {n : ℕ}
    (a : Fin (n + 1))
    (tokens : MarkedWord (n + 1))
    (ha : a ∉ (expand tokens).map edgeOfDart)
    (separated : IsSeparated tokens) :
    IsSeparated (lowerTokensAvoiding a tokens ha) := by
  rw [IsSeparated, List.disjoint_left]
  intro e heResidual heProtected
  have hrestoredResidual :
      Cancellation.restoreEdge a e ∈
        (residualDarts tokens).map edgeOfDart := by
    rw [←
      residualEdges_lowerTokensAvoiding_map_restoreEdge
        a tokens ha]
    exact List.mem_map.mpr ⟨e, heResidual, rfl⟩
  have hrestoredProtected :
      Cancellation.restoreEdge a e ∈
        protectedEdges tokens := by
    rw [←
      protectedEdges_lowerTokensAvoiding_map_restoreEdge
        a tokens ha]
    exact List.mem_map.mpr ⟨e, heProtected, rfl⟩
  exact (List.disjoint_left.mp separated)
    hrestoredResidual hrestoredProtected
theorem mem_map_edgeOfDart_expand_iff {n : ℕ}
    (tokens : MarkedWord n) (a : Fin n) :
    a ∈ (expand tokens).map edgeOfDart ↔
      a ∈ (residualDarts tokens).map edgeOfDart ∨
        a ∈ protectedEdges tokens := by
  induction tokens with
  | nil =>
      simp
  | cons token tokens ih =>
      cases token with
      | residual dart =>
          simp only [expand_cons, word_residual,
            residualDarts_cons, residualWord_residual,
            protectedEdges_cons, extractedEdges_residual,
            List.nil_append, List.map_append, List.map_cons,
            List.map_nil, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false]
          rw [ih]
          tauto
      | extracted block =>
          simp only [expand_cons, word_extracted,
            residualDarts_cons, residualWord_extracted,
            protectedEdges_cons, extractedEdges_extracted,
            List.nil_append, List.map_append,
            List.mem_append]
          rw [ExtractedBlock.mem_map_edgeOfDart_word_iff,
            ih]
          tauto
      | completed block =>
          simp only [expand_cons, word_completed,
            residualDarts_cons, residualWord_completed,
            protectedEdges_cons, extractedEdges_completed,
            List.nil_append, List.map_append,
            List.mem_append]
          rw [CompletedBlock.mem_map_edgeOfDart_word_iff,
            ih]
          tauto
theorem count_map_edgeOfDart_word_eq_residualWord_of_not_mem_extractedEdges
    {n : ℕ} (token : ReductionToken n) (a : Fin n)
    (ha : a ∉ token.extractedEdges) :
    (token.word.map edgeOfDart).count a =
      (token.residualWord.map edgeOfDart).count a := by
  cases token with
  | residual dart =>
      rfl
  | extracted block =>
      simp only [word_extracted, residualWord_extracted,
        List.map_nil, List.count_nil]
      apply List.count_eq_zero.mpr
      simpa only [ExtractedBlock.mem_map_edgeOfDart_word_iff,
        extractedEdges_extracted] using ha
  | completed block =>
      simp only [word_completed, residualWord_completed,
        List.map_nil, List.count_nil]
      apply List.count_eq_zero.mpr
      simpa only [CompletedBlock.mem_map_edgeOfDart_word_iff,
        extractedEdges_completed] using ha
theorem count_map_edgeOfDart_expand_eq_residualDarts_of_not_mem_protectedEdges
    {n : ℕ} (tokens : MarkedWord n) (a : Fin n)
    (ha : a ∉ protectedEdges tokens) :
    ((expand tokens).map edgeOfDart).count a =
      ((residualDarts tokens).map edgeOfDart).count a := by
  induction tokens with
  | nil =>
      rfl
  | cons token tokens ih =>
      have htoken : a ∉ token.extractedEdges := by
        intro hmem
        exact ha (by simp [hmem])
      have htail : a ∉ protectedEdges tokens := by
        intro hmem
        exact ha (by simp [hmem])
      simp only [expand_cons, residualDarts_cons,
        List.map_append, List.count_append]
      rw [
        count_map_edgeOfDart_word_eq_residualWord_of_not_mem_extractedEdges
          token a htoken,
        ih htail]
theorem isRotated_flatten {α : Type*}
    {lists target : List (List α)}
    (hrotated : lists.IsRotated target) :
    lists.flatten.IsRotated target.flatten := by
  rcases hrotated with ⟨steps, hsteps⟩
  let cut := steps % lists.length
  let left := lists.take cut
  let right := lists.drop cut
  have hlists : lists = left ++ right :=
    (List.take_append_drop cut lists).symm
  have htarget : target = right ++ left := by
    rw [← hsteps, List.rotate_eq_drop_append_take_mod]
  rw [hlists, htarget, List.flatten_append,
    List.flatten_append]
  exact List.isRotated_append
theorem expand_isRotated {n : ℕ}
    {tokens target : MarkedWord n}
    (hrotated : tokens.IsRotated target) :
    (expand tokens).IsRotated (expand target) := by
  exact isRotated_flatten (hrotated.map word)
theorem protectedEdges_isRotated {n : ℕ}
    {tokens target : MarkedWord n}
    (hrotated : tokens.IsRotated target) :
    (protectedEdges tokens).IsRotated
      (protectedEdges target) := by
  exact isRotated_flatten (hrotated.map extractedEdges)
theorem protectedNames_isRotated {n : ℕ}
    {tokens target : MarkedWord n}
    (hrotated : tokens.IsRotated target) :
    (protectedNames tokens).IsRotated
      (protectedNames target) := by
  exact isRotated_flatten (hrotated.map extractedNames)
theorem residualEdges_isRotated {n : ℕ}
    {tokens target : MarkedWord n}
    (hrotated : tokens.IsRotated target) :
    ((residualDarts tokens).map edgeOfDart).IsRotated
      ((residualDarts target).map edgeOfDart) := by
  exact (isRotated_flatten (hrotated.map residualWord)).map edgeOfDart
theorem IsSeparated.of_isRotated {n : ℕ}
    {tokens target : MarkedWord n}
    (separated : IsSeparated tokens)
    (hrotated : tokens.IsRotated target) :
    IsSeparated target := by
  rw [IsSeparated, List.disjoint_left]
  intro a haResidual haProtected
  exact
    (List.disjoint_left.mp separated)
      ((residualEdges_isRotated hrotated).perm.mem_iff.mpr
        haResidual)
      ((protectedEdges_isRotated hrotated).perm.mem_iff.mpr
        haProtected)
theorem IsSeparated.of_perm {n : ℕ}
    {tokens target : MarkedWord n}
    (separated : IsSeparated tokens)
    (permuted : tokens.Perm target) :
    IsSeparated target := by
  have residualPerm :
      (residualDarts tokens).Perm
        (residualDarts target) := by
    simpa [residualDarts, List.flatMap] using
      (List.Perm.flatMap permuted
        (f := residualWord) (g := residualWord)
        (fun _ _ => List.Perm.refl _))
  have protectedPerm :
      (protectedEdges tokens).Perm
        (protectedEdges target) := by
    simpa [protectedEdges, List.flatMap] using
      (List.Perm.flatMap permuted
        (f := extractedEdges) (g := extractedEdges)
        (fun _ _ => List.Perm.refl _))
  rw [IsSeparated, List.disjoint_left]
  intro edge hResidual hProtected
  exact (List.disjoint_left.mp separated)
    ((residualPerm.map edgeOfDart).mem_iff.mpr hResidual)
    (protectedPerm.mem_iff.mpr hProtected)
theorem protectedNames_perm {n : ℕ}
    {tokens target : MarkedWord n}
    (permuted : tokens.Perm target) :
    (protectedNames tokens).Perm
      (protectedNames target) := by
  simpa [protectedNames, List.flatMap] using
    (List.Perm.flatMap permuted
      (f := extractedNames) (g := extractedNames)
      (fun _ _ => List.Perm.refl _))
theorem protectedNames_nodup_of_perm {n : ℕ}
    {tokens target : MarkedWord n}
    (nodup : (protectedNames tokens).Nodup)
    (permuted : tokens.Perm target) :
    (protectedNames target).Nodup :=
  (protectedNames_perm permuted).nodup_iff.mp nodup
theorem protectedNames_ne_nil_of_perm {n : ℕ}
    {tokens target : MarkedWord n}
    (hne : protectedNames tokens ≠ [])
    (permuted : tokens.Perm target) :
    protectedNames target ≠ [] := by
  intro htarget
  apply hne
  have hlength :=
    (protectedNames_perm permuted).length_eq
  apply List.length_eq_zero_iff.mp
  rw [hlength, htarget]
  rfl
theorem residualDarts_length_of_perm {n : ℕ}
    {tokens target : MarkedWord n}
    (permuted : tokens.Perm target) :
    (residualDarts target).length =
      (residualDarts tokens).length := by
  have hperm :
      (residualDarts tokens).Perm
        (residualDarts target) := by
    simpa [residualDarts, List.flatMap] using
      (List.Perm.flatMap permuted
        (f := residualWord) (g := residualWord)
        (fun _ _ => List.Perm.refl _))
  exact hperm.length_eq.symm
theorem protectedNames_nodup_lowerTokensAvoiding {n : ℕ}
    (a : Fin (n + 1))
    (tokens : MarkedWord (n + 1))
    (ha : a ∉ (expand tokens).map edgeOfDart)
    (nodup : (protectedNames tokens).Nodup) :
    (protectedNames
      (lowerTokensAvoiding a tokens ha)).Nodup := by
  have mappedNodup :
      ((protectedNames
        (lowerTokensAvoiding a tokens ha)).map
          (Cancellation.restoreEdge a)).Nodup := by
    rw [protectedNames_lowerTokensAvoiding_map_restoreEdge]
    exact nodup
  exact mappedNodup.of_map _
theorem IsSeparated.not_mem_protected_of_mem_residual {n : ℕ}
    {tokens : MarkedWord n}
    (separated : IsSeparated tokens) (a : Fin n)
    (ha : a ∈ (residualDarts tokens).map edgeOfDart) :
    a ∉ protectedEdges tokens := by
  intro haProtected
  exact (List.disjoint_left.mp separated) ha haProtected
@[simp]
theorem expand_ofWord {n : ℕ}
    (word : SignedWord n) :
    expand (ofWord word) = word := by
  induction word with
  | nil =>
      rfl
  | cons dart word ih =>
      change
        expand (.residual dart :: ofWord word) =
          dart :: word
      rw [expand_cons, word_residual, ih]
      rfl
@[simp]
theorem residualDarts_ofWord {n : ℕ}
    (word : SignedWord n) :
    residualDarts (ofWord word) = word := by
  induction word with
  | nil =>
      rfl
  | cons dart word ih =>
      change
        residualDarts (.residual dart :: ofWord word) =
          dart :: word
      rw [residualDarts_cons, residualWord_residual, ih]
      rfl
@[simp]
theorem protectedEdges_ofWord {n : ℕ}
    (word : SignedWord n) :
    protectedEdges (ofWord word) = [] := by
  induction word with
  | nil =>
      rfl
  | cons dart word ih =>
      change
        protectedEdges (.residual dart :: ofWord word) = []
      simp [ih]
@[simp]
theorem protectedNames_ofWord {n : ℕ}
    (word : SignedWord n) :
    protectedNames (ofWord word) = [] := by
  induction word with
  | nil =>
      rfl
  | cons dart word ih =>
      change
        protectedNames (.residual dart :: ofWord word) = []
      simp [ih]
theorem exists_split_of_residualDarts_eq_append_cons {n : ℕ}
    (tokens : MarkedWord n)
    (left right : SignedWord n)
    (dart : SignedDart (Fin n))
    (hresidual :
      residualDarts tokens = left ++ dart :: right) :
    ∃ tokenLeft tokenRight,
      tokens = tokenLeft ++ .residual dart :: tokenRight ∧
        residualDarts tokenLeft = left ∧
        residualDarts tokenRight = right := by
  induction tokens generalizing left with
  | nil =>
      simp at hresidual
  | cons token tokens ih =>
      cases token with
      | extracted block =>
          simp only [residualDarts_cons, residualWord,
            List.nil_append] at hresidual
          rcases ih left hresidual with
            ⟨tokenLeft, tokenRight, htokens, hleft, hright⟩
          exact
            ⟨.extracted block :: tokenLeft, tokenRight,
              by simp [htokens],
              by
                simp only [residualDarts_cons, residualWord,
                  List.nil_append]
                exact hleft,
              hright⟩
      | completed block =>
          simp only [residualDarts_cons,
            residualWord_completed,
            List.nil_append] at hresidual
          rcases ih left hresidual with
            ⟨tokenLeft, tokenRight, htokens, hleft, hright⟩
          exact
            ⟨.completed block :: tokenLeft, tokenRight,
              by simp [htokens],
              by
                simp only [residualDarts_cons,
                  residualWord_completed,
                  List.nil_append]
                exact hleft,
              hright⟩
      | residual first =>
          cases left with
          | nil =>
              simp only [residualDarts_cons, residualWord,
                List.singleton_append, List.nil_append,
                List.cons.injEq] at hresidual
              rcases hresidual with ⟨rfl, htail⟩
              exact ⟨[], tokens, rfl, rfl, htail⟩
          | cons head left =>
              simp only [residualDarts_cons, residualWord,
                List.cons_append, List.cons.injEq,
                List.nil_append] at hresidual
              rcases hresidual with ⟨rfl, htail⟩
              rcases ih left htail with
                ⟨tokenLeft, tokenRight, htokens, hleft, hright⟩
              exact
                ⟨.residual first :: tokenLeft, tokenRight,
                  by simp [htokens], by simp [hleft], hright⟩
theorem exists_split_of_residualDarts_eq_append {n : ℕ}
    (tokens : MarkedWord n)
    (left right : SignedWord n)
    (hresidual : residualDarts tokens = left ++ right) :
    ∃ tokenLeft tokenRight,
      tokens = tokenLeft ++ tokenRight ∧
        residualDarts tokenLeft = left ∧
        residualDarts tokenRight = right := by
  induction tokens generalizing left with
  | nil =>
      have happend : left ++ right = [] := hresidual.symm
      have hparts : left = [] ∧ right = [] := by
        simpa using happend
      rcases hparts with ⟨hleft, hright⟩
      subst left
      subst right
      exact ⟨[], [], rfl, rfl, rfl⟩
  | cons token tokens ih =>
      cases token with
      | extracted block =>
          simp only [residualDarts_cons,
            residualWord_extracted, List.nil_append] at hresidual
          rcases ih left hresidual with
            ⟨tokenLeft, tokenRight, htokens, hleft, hright⟩
          exact
            ⟨.extracted block :: tokenLeft, tokenRight,
              by simp [htokens],
              by
                simp only [residualDarts_cons,
                  residualWord_extracted, List.nil_append]
                exact hleft,
              hright⟩
      | completed block =>
          simp only [residualDarts_cons,
            residualWord_completed,
            List.nil_append] at hresidual
          rcases ih left hresidual with
            ⟨tokenLeft, tokenRight, htokens, hleft, hright⟩
          exact
            ⟨.completed block :: tokenLeft, tokenRight,
              by simp [htokens],
              by
                simp only [residualDarts_cons,
                  residualWord_completed,
                  List.nil_append]
                exact hleft,
              hright⟩
      | residual first =>
          cases left with
          | nil =>
              exact
                ⟨[], .residual first :: tokens, rfl, rfl,
                  by simpa using hresidual⟩
          | cons head left =>
              simp only [residualDarts_cons,
                residualWord_residual,
                List.cons_append, List.cons.injEq] at hresidual
              rcases hresidual with ⟨rfl, htail⟩
              rcases ih left htail with
                ⟨tokenLeft, tokenRight, htokens, hleft, hright⟩
              exact
                ⟨.residual first :: tokenLeft, tokenRight,
                  by simp [htokens],
                  by simp [hleft],
                  hright⟩
theorem exists_isRotated_of_residualDarts_isRotated {n : ℕ}
    (tokens : MarkedWord n)
    {target : SignedWord n}
    (hrotated : (residualDarts tokens).IsRotated target) :
    ∃ rotatedTokens,
      tokens.IsRotated rotatedTokens ∧
        residualDarts rotatedTokens = target := by
  rcases hrotated with ⟨steps, hsteps⟩
  let cut := steps % (residualDarts tokens).length
  let left := (residualDarts tokens).take cut
  let right := (residualDarts tokens).drop cut
  have hsource :
      residualDarts tokens = left ++ right := by
    exact (List.take_append_drop cut
      (residualDarts tokens)).symm
  have htarget :
      target = right ++ left := by
    rw [← hsteps, List.rotate_eq_drop_append_take_mod]
  rcases exists_split_of_residualDarts_eq_append
      tokens left right hsource with
    ⟨tokenLeft, tokenRight, htokens, hleft, hright⟩
  refine ⟨tokenRight ++ tokenLeft, ?_, ?_⟩
  · rw [htokens]
    exact List.isRotated_append
  · rw [residualDarts_append, hright, hleft, ← htarget]
theorem exists_isRotated_residual_cons {n : ℕ}
    (tokens : MarkedWord n)
    (dart : SignedDart (Fin n))
    (remainder : SignedWord n)
    (hrotated :
      (residualDarts tokens).IsRotated (dart :: remainder)) :
    ∃ tokenRemainder,
      tokens.IsRotated
        (.residual dart :: tokenRemainder) ∧
      residualDarts tokenRemainder = remainder := by
  rcases exists_isRotated_of_residualDarts_isRotated
      tokens hrotated with
    ⟨rotatedTokens, htokens, hresidual⟩
  have hdisplay :
      residualDarts rotatedTokens =
        [] ++ dart :: remainder := by
    simpa using hresidual
  rcases exists_split_of_residualDarts_eq_append_cons
      rotatedTokens [] remainder dart hdisplay with
    ⟨tokenLeft, tokenRight, hsplit, hleft, hright⟩
  refine ⟨tokenRight ++ tokenLeft, ?_, ?_⟩
  · apply htokens.trans
    rw [hsplit]
    simpa only [List.nil_append, List.cons_append] using
      (List.isRotated_append
        (l := tokenLeft)
        (l' := .residual dart :: tokenRight))
  · rw [residualDarts_append, hright, hleft]
    simp
structure ResidualDartSplit {n : ℕ}
    (tokens : MarkedWord n)
    (left right : SignedWord n)
    (dart : SignedDart (Fin n)) where
  tokenLeft : MarkedWord n
  tokenRight : MarkedWord n
  tokens_eq :
    tokens = tokenLeft ++ .residual dart :: tokenRight
  residual_left : residualDarts tokenLeft = left
  residual_right : residualDarts tokenRight = right
noncomputable def residualDartSplit {n : ℕ}
    (tokens : MarkedWord n)
    (left right : SignedWord n)
    (dart : SignedDart (Fin n))
    (hresidual :
      residualDarts tokens = left ++ dart :: right) :
    ResidualDartSplit tokens left right dart := by
  let witness :=
    exists_split_of_residualDarts_eq_append_cons
      tokens left right dart hresidual
  let tokenLeft := Classical.choose witness
  let rightWitness := Classical.choose_spec witness
  let tokenRight := Classical.choose rightWitness
  let properties := Classical.choose_spec rightWitness
  exact
    { tokenLeft := tokenLeft
      tokenRight := tokenRight
      tokens_eq := properties.1
      residual_left := properties.2.1
      residual_right := properties.2.2 }
structure ResidualConsRotation {n : ℕ}
    (tokens : MarkedWord n)
    (dart : SignedDart (Fin n))
    (remainder : SignedWord n) where
  tokenRemainder : MarkedWord n
  rotated :
    tokens.IsRotated (.residual dart :: tokenRemainder)
  residual_remainder :
    residualDarts tokenRemainder = remainder
noncomputable def residualConsRotation {n : ℕ}
    (tokens : MarkedWord n)
    (dart : SignedDart (Fin n))
    (remainder : SignedWord n)
    (hrotated :
      (residualDarts tokens).IsRotated (dart :: remainder)) :
    ResidualConsRotation tokens dart remainder := by
  let witness :=
    exists_isRotated_residual_cons
      tokens dart remainder hrotated
  let tokenRemainder := Classical.choose witness
  let properties := Classical.choose_spec witness
  exact
    { tokenRemainder := tokenRemainder
      rotated := properties.1
      residual_remainder := properties.2 }
@[simp]
theorem expand_inverseSequence {n : ℕ}
    (tokens : MarkedWord n) :
    expand (inverseSequence tokens) =
      inverseWord (expand tokens) := by
  induction tokens with
  | nil =>
      rfl
  | cons token tokens ih =>
      have ih' :
          expand ((tokens.map inverse).reverse) =
            inverseWord (expand tokens) := by
        simpa only [inverseSequence] using ih
      simp [inverseSequence, inverseWord_append, ih']
@[simp]
theorem residualDarts_inverseSequence {n : ℕ}
    (tokens : MarkedWord n) :
    residualDarts (inverseSequence tokens) =
      inverseWord (residualDarts tokens) := by
  induction tokens with
  | nil =>
      rfl
  | cons token tokens ih =>
      have ih' :
          residualDarts ((tokens.map inverse).reverse) =
            inverseWord (residualDarts tokens) := by
        simpa only [inverseSequence] using ih
      simp [inverseSequence, inverseWord_append, ih']
@[simp]
theorem protectedEdges_inverseSequence {n : ℕ}
    (tokens : MarkedWord n) :
    protectedEdges (inverseSequence tokens) =
      (protectedEdges tokens).reverse := by
  induction tokens with
  | nil =>
      rfl
  | cons token tokens ih =>
      have ih' :
          protectedEdges ((tokens.map inverse).reverse) =
            (protectedEdges tokens).reverse := by
        simpa only [inverseSequence] using ih
      simp [inverseSequence, ih', List.reverse_append]
theorem protectedNames_inverseSequence_perm {n : ℕ}
    (tokens : MarkedWord n) :
    (protectedNames (inverseSequence tokens)).Perm
      (protectedNames tokens) := by
  induction tokens with
  | nil =>
      exact List.Perm.refl []
  | cons token tokens ih =>
      have hcombined :
          (protectedNames (inverseSequence tokens) ++
              token.inverse.extractedNames).Perm
            (protectedNames tokens ++
              token.extractedNames) :=
        List.Perm.append ih token.extractedNames_inverse_perm
      have hreordered :
          (protectedNames tokens ++
              token.extractedNames).Perm
            (token.extractedNames ++
              protectedNames tokens) :=
        List.perm_append_comm
      simpa [inverseSequence, protectedNames,
        List.flatMap] using hcombined.trans hreordered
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
open Dyck (oneFace oneFace_boundary oneFace_boundary_zero oneFaceSignedIsoOfIsRotated oneFace_edgeMultiplicity oneFace_isSurfaceValid_of_edgePerm)
namespace Pairing
open ReductionToken
structure MarkedExecutionState {n : ℕ}
    (tokens : MarkedWord n) where
  valid :
    (oneFace
      (expand tokens)).IsSurfaceValid
  separated : IsSeparated tokens
  classified : AllClassified tokens
  protectedNodup :
    (protectedNames tokens).Nodup
namespace MarkedExecutionState
theorem ofWord {n : ℕ}
    (word : SignedWord n)
    (valid : (oneFace word).IsSurfaceValid) :
    MarkedExecutionState (ReductionToken.ofWord word) where
  valid := by simpa using valid
  separated := by
    rw [IsSeparated]
    simp
  classified :=
    allClassified_ofWord word
  protectedNodup := by
    simp
theorem hasValidUsedMultiplicities_residualDarts {n : ℕ}
    {tokens : MarkedWord n}
    (state : MarkedExecutionState tokens) :
    HasValidUsedMultiplicities
      (residualDarts tokens) := by
  intro edge hedge
  have hnotProtected :
      edge ∉ protectedEdges tokens := by
    intro hprotected
    exact (List.disjoint_left.mp state.separated)
      hedge hprotected
  rw [←
    count_map_edgeOfDart_expand_eq_residualDarts_of_not_mem_protectedEdges
      tokens edge hnotProtected]
  simpa only [oneFace_edgeMultiplicity] using
    state.valid.2.2.2 edge
end MarkedExecutionState
def ActionablePairReductionFeature.block {n : ℕ}
    {word : SignedWord n} :
    ActionablePairReductionFeature word → ExtractedBlock n
  | .boundary a form => .boundary a form.negative
  | .crosscap a form => .crosscap a form.negative
  | .handle a b _ => .handle a b
namespace ActionablePairReductionFeature
def extractedEdges {n : ℕ}
    {word : SignedWord n}
    (feature : ActionablePairReductionFeature word) :
    List (Fin n) :=
  feature.block.edges
theorem extractedEdges_ne_nil {n : ℕ}
    {word : SignedWord n}
    (feature : ActionablePairReductionFeature word) :
    feature.extractedEdges ≠ [] := by
  cases feature <;>
    simp [extractedEdges, block, ExtractedBlock.edges]
theorem extractedEdges_nodup {n : ℕ}
    {word : SignedWord n}
    (feature : ActionablePairReductionFeature word) :
    feature.extractedEdges.Nodup := by
  cases feature with
  | boundary => simp [extractedEdges, block, ExtractedBlock.edges]
  | crosscap => simp [extractedEdges, block, ExtractedBlock.edges]
  | handle a b form =>
      simp [extractedEdges, block, ExtractedBlock.edges,
        form.edge_ne]
theorem extractedEdges_disjoint_residualWord {n : ℕ}
    {word : SignedWord n}
    (feature : ActionablePairReductionFeature word) :
    feature.extractedEdges.Disjoint
      (feature.residualWord.map edgeOfDart) := by
  cases feature with
  | boundary a form =>
      simpa [extractedEdges, block, ExtractedBlock.edges,
        residualWord] using form.edge_not_mem_remainder
  | crosscap a form =>
      simp [extractedEdges, block, ExtractedBlock.edges,
        residualWord, map_edgeOfDart_inverseWord,
        form.edge_not_mem_remainder,
        form.edge_not_mem_between]
  | handle a b form =>
      simp [extractedEdges, block, ExtractedBlock.edges,
        residualWord, form.a_not_mem_remainder,
        form.a_not_mem_beforeOutsideB,
        form.a_not_mem_beforeNegA,
        form.a_not_mem_beforeB,
        form.b_not_mem_remainder,
        form.b_not_mem_beforeOutsideB,
        form.b_not_mem_beforeNegA,
        form.b_not_mem_beforeB]
theorem extractedEdges_subset_source {n : ℕ}
    {word : SignedWord n}
    (feature : ActionablePairReductionFeature word) :
    ∀ e ∈ feature.extractedEdges, e ∈ word.map edgeOfDart := by
  intro e he
  cases feature with
  | boundary a form =>
      have hperm := (form.rotated.map edgeOfDart).perm
      rw [hperm.mem_iff]
      simp only [extractedEdges, block, ExtractedBlock.edges,
        List.mem_singleton] at he
      subst e
      simp
  | crosscap a form =>
      have hperm := (form.rotated.map edgeOfDart).perm
      rw [hperm.mem_iff]
      simp only [extractedEdges, block, ExtractedBlock.edges,
        List.mem_singleton] at he
      subst e
      simp
  | handle a b form =>
      have hperm := (form.rotated.map edgeOfDart).perm
      rw [hperm.mem_iff]
      simp only [extractedEdges, ExtractedBlock.edges, block, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp
end ActionablePairReductionFeature
inductive MarkedActionablePairReductionFeature {n : ℕ}
    (tokens : MarkedWord n)
  | boundary (a : Fin n)
      (form :
        BoundaryOccurrenceForm
          (residualDarts tokens) a)
      (remainderTokens : MarkedWord n)
      (rotated :
        tokens.IsRotated
          (.residual (dart a form.negative) ::
            remainderTokens))
      (residual_remainder :
        residualDarts remainderTokens =
          form.remainder)
  | crosscap (a : Fin n)
      (form :
        CrosscapOccurrenceForm
          (residualDarts tokens) a)
      (betweenTokens remainderTokens :
        MarkedWord n)
      (rotated :
        tokens.IsRotated
          (.residual (dart a form.negative) ::
            betweenTokens ++
            .residual (dart a form.negative) ::
            remainderTokens))
      (residual_between :
        residualDarts betweenTokens =
          form.between)
      (residual_remainder :
        residualDarts remainderTokens =
          form.remainder)
  | handle (a b : Fin n)
      (form :
        InterleavedOccurrenceForm
          (residualDarts tokens) a b)
      (beforeBTokens beforeNegATokens
        beforeOutsideBTokens remainderTokens :
        MarkedWord n)
      (rotated :
        tokens.IsRotated
          (.residual (.pos a) ::
            beforeBTokens ++
            .residual (dart b form.bNegativeInside) ::
            beforeNegATokens ++
            .residual (.neg a) ::
            beforeOutsideBTokens ++
            .residual (dart b (!form.bNegativeInside)) ::
            remainderTokens))
      (residual_beforeB :
        residualDarts beforeBTokens =
          form.beforeB)
      (residual_beforeNegA :
        residualDarts beforeNegATokens =
          form.beforeNegA)
      (residual_beforeOutsideB :
        residualDarts beforeOutsideBTokens =
          form.beforeOutsideB)
      (residual_remainder :
        residualDarts remainderTokens =
          form.remainder)
namespace MarkedActionablePairReductionFeature
def residualFeature {n : ℕ}
    {tokens : MarkedWord n} :
    MarkedActionablePairReductionFeature tokens →
      ActionablePairReductionFeature
        (residualDarts tokens)
  | .boundary a form _ _ _ => .boundary a form
  | .crosscap a form _ _ _ _ _ => .crosscap a form
  | .handle a b form _ _ _ _ _ _ _ _ _ =>
      .handle a b form
def targetTokens {n : ℕ}
    {tokens : MarkedWord n} :
    MarkedActionablePairReductionFeature tokens →
      MarkedWord n
  | marked@(.boundary _ _ remainderTokens _ _) =>
      .extracted marked.residualFeature.block ::
        remainderTokens
  | .crosscap a form betweenTokens
      remainderTokens _ _ _ =>
      .completed (.crosscap a form.negative) ::
        inverseSequence remainderTokens ++
        betweenTokens
  | .handle a b _ beforeBTokens
      beforeNegATokens beforeOutsideBTokens
      remainderTokens _ _ _ _ _ =>
      .completed (.handle a b) ::
        remainderTokens ++ beforeOutsideBTokens ++
        beforeNegATokens ++ beforeBTokens
noncomputable def lift {n : ℕ}
    {tokens : MarkedWord n}
    (feature :
      ActionablePairReductionFeature
        (residualDarts tokens)) :
    MarkedActionablePairReductionFeature tokens := by
  cases feature with
  | boundary a form =>
      let lifted :=
        residualConsRotation
          tokens (dart a form.negative) form.remainder
          form.rotated
      exact .boundary a form lifted.tokenRemainder
        lifted.rotated lifted.residual_remainder
  | crosscap a form =>
      have hhead :
          (residualDarts tokens).IsRotated
            (dart a form.negative ::
              (form.between ++
                dart a form.negative :: form.remainder)) := by
        simpa only [List.cons_append,
          List.append_assoc] using form.rotated
      let headLift :=
        residualConsRotation
          tokens (dart a form.negative)
          (form.between ++
            dart a form.negative :: form.remainder)
          hhead
      let split :=
        residualDartSplit
          headLift.tokenRemainder form.between
          form.remainder (dart a form.negative)
          headLift.residual_remainder
      have hrotated' :
          tokens.IsRotated
            (.residual (dart a form.negative) ::
              split.tokenLeft ++
              .residual (dart a form.negative) ::
              split.tokenRight) := by
        have hrotated := headLift.rotated
        rw [split.tokens_eq] at hrotated
        simpa only [List.cons_append,
          List.append_assoc] using hrotated
      exact .crosscap a form split.tokenLeft
        split.tokenRight hrotated'
        split.residual_left split.residual_right
  | handle a b form =>
      have hhead :
          (residualDarts tokens).IsRotated
            (.pos a ::
              (form.beforeB ++
                dart b form.bNegativeInside ::
                form.beforeNegA ++
                .neg a ::
                form.beforeOutsideB ++
                dart b (!form.bNegativeInside) ::
                form.remainder)) := by
        simpa only [List.cons_append,
          List.append_assoc] using form.rotated
      let headLift :=
        residualConsRotation
          tokens (.pos a)
          (form.beforeB ++
            dart b form.bNegativeInside ::
            form.beforeNegA ++
            .neg a ::
            form.beforeOutsideB ++
            dart b (!form.bNegativeInside) ::
            form.remainder)
          hhead
      let splitB :=
        residualDartSplit
          headLift.tokenRemainder form.beforeB
          (form.beforeNegA ++
            .neg a ::
            form.beforeOutsideB ++
            dart b (!form.bNegativeInside) ::
            form.remainder)
          (dart b form.bNegativeInside)
          (by
            simpa only [List.cons_append,
              List.append_assoc] using
              headLift.residual_remainder)
      let splitNegA :=
        residualDartSplit
          splitB.tokenRight form.beforeNegA
          (form.beforeOutsideB ++
            dart b (!form.bNegativeInside) ::
            form.remainder)
          (.neg a)
          (by
            simpa only [List.cons_append,
              List.append_assoc] using
              splitB.residual_right)
      let splitOutsideB :=
        residualDartSplit
          splitNegA.tokenRight form.beforeOutsideB
          form.remainder
          (dart b (!form.bNegativeInside))
          splitNegA.residual_right
      have hrotated' :
          tokens.IsRotated
            (.residual (.pos a) ::
              splitB.tokenLeft ++
              .residual (dart b form.bNegativeInside) ::
              splitNegA.tokenLeft ++
              .residual (.neg a) ::
              splitOutsideB.tokenLeft ++
              .residual (dart b (!form.bNegativeInside)) ::
              splitOutsideB.tokenRight) := by
        have hrotated := headLift.rotated
        rw [splitB.tokens_eq, splitNegA.tokens_eq,
          splitOutsideB.tokens_eq] at hrotated
        simpa only [List.cons_append,
          List.append_assoc] using hrotated
      exact .handle a b form splitB.tokenLeft
        splitNegA.tokenLeft splitOutsideB.tokenLeft
        splitOutsideB.tokenRight hrotated'
        splitB.residual_left splitNegA.residual_left
        splitOutsideB.residual_left
        splitOutsideB.residual_right
theorem residualDarts_targetTokens {n : ℕ}
    {tokens : MarkedWord n}
    (marked : MarkedActionablePairReductionFeature tokens) :
    residualDarts marked.targetTokens =
      marked.residualFeature.residualWord := by
  cases marked with
  | boundary a form remainderTokens _ hremainder =>
      simp [targetTokens, residualFeature,
        ActionablePairReductionFeature.residualWord,
        hremainder]
  | crosscap a form betweenTokens remainderTokens
      _ hbetween hremainder =>
      simp [targetTokens, residualFeature,
        ActionablePairReductionFeature.residualWord,
        hbetween, hremainder]
  | handle a b form beforeBTokens beforeNegATokens
      beforeOutsideBTokens remainderTokens _
      hbeforeB hbeforeNegA hbeforeOutsideB hremainder =>
      simp [targetTokens, residualFeature,
        ActionablePairReductionFeature.residualWord,
        hbeforeB, hbeforeNegA, hbeforeOutsideB,
        hremainder, List.append_assoc]
theorem targetTokens_allClassified {n : ℕ}
    {tokens : MarkedWord n}
    (marked : MarkedActionablePairReductionFeature tokens)
    (classified : AllClassified tokens) :
    AllClassified marked.targetTokens := by
  cases marked with
  | boundary a form remainderTokens rotated _ =>
      have displayed :=
        classified.of_isRotated rotated
      have remainderClassified :
          AllClassified remainderTokens := by
        intro token htoken
        exact displayed token (by simp [htoken])
      rw [targetTokens,
        allClassified_cons]
      exact ⟨trivial, remainderClassified⟩
  | crosscap a form betweenTokens remainderTokens
      rotated _ _ =>
      have displayed :=
        classified.of_isRotated rotated
      have betweenClassified :
          AllClassified betweenTokens := by
        intro token htoken
        exact displayed token (by simp [htoken])
      have remainderClassified :
          AllClassified remainderTokens := by
        intro token htoken
        exact displayed token (by simp [htoken])
      change AllClassified
        ((.completed (.crosscap a form.negative) ::
            inverseSequence remainderTokens) ++
          betweenTokens)
      apply AllClassified.append
      · rw [allClassified_cons]
        exact
          ⟨trivial,
            remainderClassified.inverseSequence⟩
      · exact betweenClassified
  | handle a b form beforeBTokens beforeNegATokens
      beforeOutsideBTokens remainderTokens rotated _ _ _ _ =>
      have displayed :=
        classified.of_isRotated rotated
      have beforeBClassified :
          AllClassified beforeBTokens := by
        intro token htoken
        exact displayed token (by simp [htoken])
      have beforeNegAClassified :
          AllClassified beforeNegATokens := by
        intro token htoken
        exact displayed token (by simp [htoken])
      have beforeOutsideBClassified :
          AllClassified beforeOutsideBTokens := by
        intro token htoken
        exact displayed token (by simp [htoken])
      have remainderClassified :
          AllClassified remainderTokens := by
        intro token htoken
        exact displayed token (by simp [htoken])
      change AllClassified
        (((((.completed (.handle a b) ::
            remainderTokens) ++ beforeOutsideBTokens) ++
            beforeNegATokens) ++ beforeBTokens))
      exact
        (((by
              rw [allClassified_cons]
              exact
                ⟨trivial, remainderClassified⟩ :
            AllClassified
              (.completed (.handle a b) ::
                remainderTokens)).append
            beforeOutsideBClassified).append
          beforeNegAClassified).append
        beforeBClassified
theorem mem_protectedEdges_targetTokens_iff {n : ℕ}
    {tokens : MarkedWord n}
    (marked : MarkedActionablePairReductionFeature tokens)
    (e : Fin n) :
    e ∈ protectedEdges marked.targetTokens ↔
      e ∈ marked.residualFeature.extractedEdges ∨
        e ∈ protectedEdges tokens := by
  cases marked with
  | boundary a form remainderTokens rotated hremainder =>
      rw [(protectedEdges_isRotated
        rotated).perm.mem_iff]
      simp [targetTokens, residualFeature,
        ActionablePairReductionFeature.extractedEdges,
        ActionablePairReductionFeature.block,
        ExtractedBlock.edges]
  | crosscap a form betweenTokens remainderTokens
      rotated hbetween hremainder =>
      rw [(protectedEdges_isRotated
        rotated).perm.mem_iff]
      simp [targetTokens, residualFeature,
        ActionablePairReductionFeature.extractedEdges,
        ActionablePairReductionFeature.block,
        ExtractedBlock.edges, CompletedBlock.edges]
      tauto
  | handle a b form beforeBTokens beforeNegATokens
      beforeOutsideBTokens remainderTokens rotated
      hbeforeB hbeforeNegA hbeforeOutsideB hremainder =>
      rw [(protectedEdges_isRotated
        rotated).perm.mem_iff]
      simp [targetTokens, residualFeature,
        ActionablePairReductionFeature.extractedEdges,
        ActionablePairReductionFeature.block,
        ExtractedBlock.edges, CompletedBlock.edges]
      tauto
theorem protectedNames_targetTokens_perm {n : ℕ}
    {tokens : MarkedWord n}
    (marked : MarkedActionablePairReductionFeature tokens) :
    (protectedNames
      marked.targetTokens).Perm
        (marked.residualFeature.extractedEdges ++
          protectedNames tokens) := by
  cases marked with
  | boundary a form remainderTokens rotated _ =>
      have hsource :
          (protectedNames tokens).Perm
            (protectedNames remainderTokens) := by
        simpa using
          (protectedNames_isRotated
            rotated).perm
      simpa [targetTokens, residualFeature,
        ActionablePairReductionFeature.extractedEdges,
        ActionablePairReductionFeature.block,
        ExtractedBlock.edges] using
          List.Perm.cons a hsource.symm
  | crosscap a form betweenTokens remainderTokens
      rotated _ _ =>
      have hsource :
          (protectedNames tokens).Perm
            (protectedNames betweenTokens ++
              protectedNames remainderTokens) := by
        simpa using
          (protectedNames_isRotated
            rotated).perm
      have hinverse :=
        protectedNames_inverseSequence_perm
          remainderTokens
      have hreorder :
          (protectedNames
                (inverseSequence remainderTokens) ++
              protectedNames betweenTokens).Perm
            (protectedNames tokens) :=
        (List.Perm.append hinverse
            (List.Perm.refl _)).trans
          (List.perm_append_comm.trans hsource.symm)
      simpa [targetTokens, residualFeature,
        ActionablePairReductionFeature.extractedEdges,
        ActionablePairReductionFeature.block,
        ExtractedBlock.edges, CompletedBlock.names,
        List.append_assoc] using
          List.Perm.cons a hreorder
  | handle a b form beforeBTokens beforeNegATokens
      beforeOutsideBTokens remainderTokens rotated _ _ _ _ =>
      have hsource :
          (protectedNames tokens).Perm
            (protectedNames beforeBTokens ++
              protectedNames beforeNegATokens ++
              protectedNames beforeOutsideBTokens ++
              protectedNames remainderTokens) := by
        simpa [List.append_assoc] using
          (protectedNames_isRotated
            rotated).perm
      let segments :=
        [protectedNames beforeBTokens,
          protectedNames beforeNegATokens,
          protectedNames beforeOutsideBTokens,
          protectedNames remainderTokens]
      have hsegments :
          ([protectedNames remainderTokens,
              protectedNames beforeOutsideBTokens,
              protectedNames beforeNegATokens,
              protectedNames beforeBTokens] :
            List (List (Fin n))).Perm segments := by
        simpa [segments] using List.reverse_perm segments
      have hreorder :
          (protectedNames remainderTokens ++
              protectedNames beforeOutsideBTokens ++
              protectedNames beforeNegATokens ++
              protectedNames beforeBTokens).Perm
            (protectedNames tokens) := by
        have hflatten :=
          List.Perm.flatMap hsegments
            (f := id) (g := id)
            (fun _ _ => List.Perm.refl _)
        have hflatten' :
            (protectedNames remainderTokens ++
                protectedNames beforeOutsideBTokens ++
                protectedNames beforeNegATokens ++
                protectedNames beforeBTokens).Perm
              (protectedNames beforeBTokens ++
                protectedNames beforeNegATokens ++
                protectedNames beforeOutsideBTokens ++
                protectedNames remainderTokens) := by
          simpa [segments, List.flatMap,
            List.append_assoc] using hflatten
        exact hflatten'.trans hsource.symm
      simpa [targetTokens, residualFeature,
        ActionablePairReductionFeature.extractedEdges,
        ActionablePairReductionFeature.block,
        ExtractedBlock.edges, CompletedBlock.names,
        List.append_assoc] using
          (List.Perm.cons a (List.Perm.cons b hreorder))
theorem protectedNames_targetTokens_ne_nil {n : ℕ}
    {tokens : MarkedWord n}
    (marked : MarkedActionablePairReductionFeature tokens) :
    protectedNames marked.targetTokens ≠ [] := by
  intro hnil
  obtain ⟨edge, hedge⟩ :=
    List.exists_mem_of_ne_nil
      marked.residualFeature.extractedEdges
      marked.residualFeature.extractedEdges_ne_nil
  have htarget :
      edge ∈
        protectedNames
          marked.targetTokens :=
    marked.protectedNames_targetTokens_perm.mem_iff.mpr
      (List.mem_append.mpr (Or.inl hedge))
  simp [hnil] at htarget
theorem targetTokens_protectedNames_nodup {n : ℕ}
    {tokens : MarkedWord n}
    (marked : MarkedActionablePairReductionFeature tokens)
    (separated : IsSeparated tokens)
    (nodup :
      (protectedNames tokens).Nodup) :
    (protectedNames
      marked.targetTokens).Nodup := by
  apply marked.protectedNames_targetTokens_perm.nodup_iff.mpr
  rw [List.nodup_append]
  refine
    ⟨marked.residualFeature.extractedEdges_nodup,
      nodup, ?_⟩
  intro edge hnew oldEdge hold heq
  subst oldEdge
  have hresidual :
      edge ∈
        (residualDarts tokens).map
          edgeOfDart :=
    marked.residualFeature.extractedEdges_subset_source
      edge hnew
  have hprotected :
      edge ∈ protectedEdges tokens :=
    (mem_protectedNames_iff_mem_protectedEdges
      tokens edge).mp hold
  exact (List.disjoint_left.mp separated)
    hresidual hprotected
theorem targetTokens_isSeparated {n : ℕ}
    {tokens : MarkedWord n}
    (marked : MarkedActionablePairReductionFeature tokens)
    (separated : IsSeparated tokens) :
    IsSeparated marked.targetTokens := by
  rw [IsSeparated, List.disjoint_left]
  intro e heResidual heProtected
  have heFeatureResidual :
      e ∈ marked.residualFeature.residualWord.map edgeOfDart := by
    simpa only [marked.residualDarts_targetTokens] using
      heResidual
  rw [marked.mem_protectedEdges_targetTokens_iff] at heProtected
  rcases heProtected with heNew | heOld
  · exact
      (List.disjoint_left.mp
        marked.residualFeature.extractedEdges_disjoint_residualWord)
        heNew heFeatureResidual
  · have heSourceResidual :
        e ∈
          (residualDarts tokens).map
            edgeOfDart :=
      marked.residualFeature.mem_source_of_mem_residualWord
        e heFeatureResidual
    exact (List.disjoint_left.mp separated)
      heSourceResidual heOld
def expandedFeature {n : ℕ}
    {tokens : MarkedWord n}
    (marked : MarkedActionablePairReductionFeature tokens)
    (separated : IsSeparated tokens) :
    ActionablePairReductionFeature
      (expand tokens) := by
  cases marked with
  | boundary a form remainderTokens rotated hremainder =>
      have separatedDisplayed :=
        separated.of_isRotated rotated
      have haResidual :
          a ∈
            (residualDarts
              (.residual (dart a form.negative) ::
                remainderTokens)).map edgeOfDart := by
        simp
      have haProtected :=
        separatedDisplayed.not_mem_protected_of_mem_residual
          a haResidual
      refine .boundary a
        { negative := form.negative
          remainder := expand remainderTokens
          rotated := ?_
          edge_not_mem_remainder := ?_ }
      · simpa only [expand_cons,
          word_residual,
          List.singleton_append] using
          expand_isRotated rotated
      · rw [mem_map_edgeOfDart_expand_iff]
        simp only [not_or]
        refine ⟨?_, ?_⟩
        · simpa only [hremainder] using
            form.edge_not_mem_remainder
        · intro ha
          apply haProtected
          simpa using ha
  | crosscap a form betweenTokens remainderTokens
      rotated hbetween hremainder =>
      have separatedDisplayed :=
        separated.of_isRotated rotated
      have haResidual :
          a ∈
            (residualDarts
              (.residual (dart a form.negative) ::
                betweenTokens ++
                .residual (dart a form.negative) ::
                remainderTokens)).map edgeOfDart := by
        simp
      have haProtected :=
        separatedDisplayed.not_mem_protected_of_mem_residual
          a haResidual
      refine .crosscap a
        { negative := form.negative
          between := expand betweenTokens
          remainder := expand remainderTokens
          rotated := ?_
          edge_not_mem_between := ?_
          edge_not_mem_remainder := ?_ }
      · simpa only [expand_cons,
          word_residual,
          expand_append,
          List.singleton_append, List.nil_append,
          List.cons_append,
          List.append_assoc] using
          expand_isRotated rotated
      · rw [mem_map_edgeOfDart_expand_iff]
        simp only [not_or]
        refine ⟨?_, ?_⟩
        · simpa only [hbetween] using
            form.edge_not_mem_between
        · intro ha
          apply haProtected
          simp only [protectedEdges_cons,
            extractedEdges_residual,
            List.nil_append,
            protectedEdges_append,
            List.mem_append]
          exact Or.inl ha
      · rw [mem_map_edgeOfDart_expand_iff]
        simp only [not_or]
        refine ⟨?_, ?_⟩
        · simpa only [hremainder] using
            form.edge_not_mem_remainder
        · intro ha
          apply haProtected
          simp only [protectedEdges_cons,
            extractedEdges_residual,
            List.nil_append,
            protectedEdges_append,
            List.mem_append]
          exact Or.inr ha
  | handle a b form beforeBTokens beforeNegATokens
      beforeOutsideBTokens remainderTokens rotated
      hbeforeB hbeforeNegA hbeforeOutsideB hremainder =>
      have separatedDisplayed :=
        separated.of_isRotated rotated
      have haResidual :
          a ∈
            (residualDarts
              (.residual (.pos a) ::
                beforeBTokens ++
                .residual (dart b form.bNegativeInside) ::
                beforeNegATokens ++
                .residual (.neg a) ::
                beforeOutsideBTokens ++
                .residual (dart b (!form.bNegativeInside)) ::
                remainderTokens)).map edgeOfDart := by
        simp
      have hbResidual :
          b ∈
            (residualDarts
              (.residual (.pos a) ::
                beforeBTokens ++
                .residual (dart b form.bNegativeInside) ::
                beforeNegATokens ++
                .residual (.neg a) ::
                beforeOutsideBTokens ++
                .residual (dart b (!form.bNegativeInside)) ::
                remainderTokens)).map edgeOfDart := by
        simp
      have haProtected :=
        separatedDisplayed.not_mem_protected_of_mem_residual
          a haResidual
      have hbProtected :=
        separatedDisplayed.not_mem_protected_of_mem_residual
          b hbResidual
      have haBeforeB : a ∉ protectedEdges beforeBTokens := by
        intro ha; exact haProtected (by simp [ha])
      have haBeforeNegA : a ∉ protectedEdges beforeNegATokens := by
        intro ha; exact haProtected (by simp [ha])
      have haBeforeOutsideB :
          a ∉
            protectedEdges
              beforeOutsideBTokens := by
        intro ha; exact haProtected (by simp [ha])
      have haRemainder : a ∉ protectedEdges remainderTokens := by
        intro ha; exact haProtected (by simp [ha])
      have hbBeforeB : b ∉ protectedEdges beforeBTokens := by
        intro hb; exact hbProtected (by simp [hb])
      have hbBeforeNegA : b ∉ protectedEdges beforeNegATokens := by
        intro hb; exact hbProtected (by simp [hb])
      have hbBeforeOutsideB :
          b ∉
            protectedEdges
              beforeOutsideBTokens := by
        intro hb; exact hbProtected (by simp [hb])
      have hbRemainder : b ∉ protectedEdges remainderTokens := by
        intro hb; exact hbProtected (by simp [hb])
      refine .handle a b
        { bNegativeInside := form.bNegativeInside
          beforeB := expand beforeBTokens
          beforeNegA := expand beforeNegATokens
          beforeOutsideB :=
            expand beforeOutsideBTokens
          remainder := expand remainderTokens
          rotated := ?_
          edge_ne := form.edge_ne
          a_not_mem_beforeB := ?_
          a_not_mem_beforeNegA := ?_
          a_not_mem_beforeOutsideB := ?_
          a_not_mem_remainder := ?_
          b_not_mem_beforeB := ?_
          b_not_mem_beforeNegA := ?_
          b_not_mem_beforeOutsideB := ?_
          b_not_mem_remainder := ?_ }
      · simpa only [expand_cons,
          word_residual,
          expand_append,
          List.singleton_append, List.nil_append,
          List.cons_append,
          List.append_assoc] using
          expand_isRotated rotated
      all_goals
        rw [mem_map_edgeOfDart_expand_iff]
        simp only [not_or]
      · exact ⟨by simpa only [hbeforeB] using
          form.a_not_mem_beforeB, haBeforeB⟩
      · exact ⟨by simpa only [hbeforeNegA] using
          form.a_not_mem_beforeNegA, haBeforeNegA⟩
      · exact ⟨by simpa only [hbeforeOutsideB] using
          form.a_not_mem_beforeOutsideB, haBeforeOutsideB⟩
      · exact ⟨by simpa only [hremainder] using
          form.a_not_mem_remainder, haRemainder⟩
      · exact ⟨by simpa only [hbeforeB] using
          form.b_not_mem_beforeB, hbBeforeB⟩
      · exact ⟨by simpa only [hbeforeNegA] using
          form.b_not_mem_beforeNegA, hbBeforeNegA⟩
      · exact ⟨by simpa only [hbeforeOutsideB] using
          form.b_not_mem_beforeOutsideB, hbBeforeOutsideB⟩
      · exact ⟨by simpa only [hremainder] using
          form.b_not_mem_remainder, hbRemainder⟩
theorem expandedFeature_block_word_append_residualWord {n : ℕ}
    {tokens : MarkedWord n}
    (marked : MarkedActionablePairReductionFeature tokens)
    (separated : IsSeparated tokens) :
    (marked.expandedFeature separated).block.word ++
        (marked.expandedFeature separated).residualWord =
      expand marked.targetTokens := by
  cases marked with
  | boundary =>
      simp [expandedFeature, targetTokens,
        residualFeature,
        ActionablePairReductionFeature.block,
        ActionablePairReductionFeature.residualWord,
        ExtractedBlock.word]
  | crosscap =>
      simp [expandedFeature, targetTokens,
        ActionablePairReductionFeature.block,
        ActionablePairReductionFeature.residualWord,
        ExtractedBlock.word, CompletedBlock.word]
  | handle =>
      simp [expandedFeature, targetTokens,
        ActionablePairReductionFeature.block,
        ActionablePairReductionFeature.residualWord,
        ExtractedBlock.word, CompletedBlock.word,
        List.append_assoc]
end MarkedActionablePairReductionFeature
structure MarkedCancellablePair {n : ℕ}
    (tokens : MarkedWord (n + 1)) where
  edge : Fin (n + 1)
  negativeFirst : Bool
  tailTokens : MarkedWord (n + 1)
  rotated :
    tokens.IsRotated
      (.residual (dart edge negativeFirst) ::
        .residual (dart edge (!negativeFirst)) ::
        tailTokens)
namespace MarkedCancellablePair
def expandedPair {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedCancellablePair tokens) :
    CancellablePair (expand tokens) where
  edge := pair.edge
  tail := expand pair.tailTokens
  negativeFirst := pair.negativeFirst
  rotated := by
    have hrotated :=
      expand_isRotated pair.rotated
    cases hnegative : pair.negativeFirst <;>
      simp only [dart, hnegative, Bool.not_false, Bool.not_true,
        expand_cons, word_residual, List.cons_append,
        List.nil_append, inversePair] at hrotated ⊢ <;>
      exact hrotated
theorem edge_not_mem_tailTokens {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedCancellablePair tokens)
    (valid :
      (oneFace
        (expand tokens)).IsSurfaceValid) :
    pair.edge ∉
      (expand pair.tailTokens).map edgeOfDart :=
  pair.expandedPair.edge_not_mem_tail valid
theorem tailTokens_isSeparated {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedCancellablePair tokens)
    (separated : IsSeparated tokens) :
    IsSeparated pair.tailTokens := by
  have separatedDisplayed :=
    separated.of_isRotated pair.rotated
  rw [IsSeparated,
    List.disjoint_left] at separatedDisplayed ⊢
  intro e heResidual heProtected
  apply separatedDisplayed
  · simp only [residualDarts_cons,
      residualWord_residual,
      List.singleton_append, List.map_cons,
      edgeOfDart_dart, List.mem_cons]
    exact Or.inr (Or.inr heResidual)
  · simpa only [protectedEdges_cons,
      extractedEdges_residual,
      List.nil_append] using heProtected
theorem tailTokens_protectedNames_nodup {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedCancellablePair tokens)
    (nodup :
      (protectedNames tokens).Nodup) :
    (protectedNames pair.tailTokens).Nodup := by
  have displayedNodup :=
    (protectedNames_isRotated
      pair.rotated).nodup_iff.mp nodup
  simpa using displayedNodup
end MarkedCancellablePair
structure MarkedResidualCancellablePair {n : ℕ}
    (tokens : MarkedWord n) where
  edge : Fin n
  negativeFirst : Bool
  betweenTokens : MarkedWord n
  tailTokens : MarkedWord n
  rotated :
    tokens.IsRotated
      (.residual (dart edge negativeFirst) ::
        betweenTokens ++
        .residual (dart edge (!negativeFirst)) ::
        tailTokens)
  residual_between :
    residualDarts betweenTokens = []
namespace MarkedResidualCancellablePair
noncomputable def lift {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair :
      CancellablePair
        (residualDarts tokens)) :
    MarkedResidualCancellablePair tokens := by
  have hresidual :
      (residualDarts tokens).IsRotated
        (dart pair.edge pair.negativeFirst ::
          dart pair.edge (!pair.negativeFirst) ::
          pair.tail) := by
    cases hnegative : pair.negativeFirst <;>
      simpa [inversePair, dart, hnegative] using
        pair.rotated
  let headLift :=
    residualConsRotation
      tokens (dart pair.edge pair.negativeFirst)
      (dart pair.edge (!pair.negativeFirst) ::
        pair.tail)
      hresidual
  let split :=
    residualDartSplit
      headLift.tokenRemainder [] pair.tail
      (dart pair.edge (!pair.negativeFirst))
      (by simpa using headLift.residual_remainder)
  have hrotated :
      tokens.IsRotated
        (.residual
            (dart pair.edge pair.negativeFirst) ::
          split.tokenLeft ++
          .residual
            (dart pair.edge (!pair.negativeFirst)) ::
          split.tokenRight) := by
    have h := headLift.rotated
    rw [split.tokens_eq] at h
    simpa only [List.cons_append,
      List.append_assoc] using h
  exact
    { edge := pair.edge
      negativeFirst := pair.negativeFirst
      betweenTokens := split.tokenLeft
      tailTokens := split.tokenRight
      rotated := hrotated
      residual_between := split.residual_left }
def toAdjacent {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (hempty : pair.betweenTokens = []) :
    MarkedCancellablePair tokens where
  edge := pair.edge
  negativeFirst := pair.negativeFirst
  tailTokens := pair.tailTokens
  rotated := by
    simpa [hempty] using pair.rotated
theorem edge_not_mem_between_and_tail {n : ℕ}
    {tokens : MarkedWord n}
    (pair : MarkedResidualCancellablePair tokens)
    (valid :
      (oneFace
        (expand tokens)).IsSurfaceValid) :
    pair.edge ∉
        (expand pair.betweenTokens).map
          edgeOfDart ∧
      pair.edge ∉
        (expand pair.tailTokens).map
          edgeOfDart := by
  let displayed :=
    dart pair.edge pair.negativeFirst ::
      expand pair.betweenTokens ++
      dart pair.edge (!pair.negativeFirst) ::
      expand pair.tailTokens
  have hexpanded :
      (expand tokens).IsRotated displayed := by
    simpa [displayed, expand_cons,
      expand_append,
      word_residual,
      List.append_assoc] using
        expand_isRotated pair.rotated
  have hmultiplicity := valid.2.2.2 pair.edge
  rw [oneFace_edgeMultiplicity] at hmultiplicity
  have hcount :=
    (hexpanded.map edgeOfDart).perm.count_eq
      pair.edge
  have hdisplayed :
      (displayed.map edgeOfDart).count pair.edge = 2 := by
    have hlower :
        2 ≤
          (displayed.map edgeOfDart).count pair.edge := by
      simp [displayed]
      omega
    omega
  have hsum :
      (displayed.map edgeOfDart).count pair.edge =
        2 +
          ((expand
              pair.betweenTokens).map
            edgeOfDart).count pair.edge +
          ((expand
              pair.tailTokens).map
            edgeOfDart).count pair.edge := by
    simp [displayed]
    omega
  constructor
  · intro hmem
    have hpositive :
        0 <
          ((expand
              pair.betweenTokens).map
            edgeOfDart).count pair.edge :=
      List.count_pos_iff.mpr hmem
    omega
  · intro hmem
    have hpositive :
        0 <
          ((expand
              pair.tailTokens).map
            edgeOfDart).count pair.edge :=
      List.count_pos_iff.mpr hmem
    omega
theorem residualDarts_length_eq {n : ℕ}
    {tokens : MarkedWord n}
    (pair : MarkedResidualCancellablePair tokens) :
    (residualDarts tokens).length =
      2 +
        (residualDarts
          pair.tailTokens).length := by
  have hlength :=
    (residualEdges_isRotated
      pair.rotated).perm.length_eq
  simp [pair.residual_between] at hlength
  omega
end MarkedResidualCancellablePair
structure MarkedBoundaryClosure {n : ℕ}
    (tokens : MarkedWord n) where
  carrier : Fin n
  hole : Fin n
  carrierNegative : Bool
  holeNegative : Bool
  tailTokens : MarkedWord n
  rotated :
    tokens.IsRotated
      (.residual (dart carrier carrierNegative) ::
        .extracted (.boundary hole holeNegative) ::
        .residual (dart carrier (!carrierNegative)) ::
        tailTokens)
namespace MarkedBoundaryClosure
def boundaryWord {n : ℕ} {tokens : MarkedWord n}
    (closure : MarkedBoundaryClosure tokens) :
    SignedWord n :=
  [dart closure.carrier closure.carrierNegative,
    dart closure.hole closure.holeNegative,
    dart closure.carrier (!closure.carrierNegative)]
def targetTokens {n : ℕ} {tokens : MarkedWord n}
    (closure : MarkedBoundaryClosure tokens) :
    MarkedWord n :=
  .completed (.boundary closure.carrier closure.hole
    closure.carrierNegative closure.holeNegative) ::
    closure.tailTokens
theorem expand_isRotated_target {n : ℕ}
    {tokens : MarkedWord n}
    (closure : MarkedBoundaryClosure tokens) :
    (expand tokens).IsRotated
      (expand closure.targetTokens) := by
  have hexpanded :=
    expand_isRotated closure.rotated
  simpa [targetTokens, boundaryWord,
    CompletedBlock.word, boundaryLoopWord,
    ExtractedBlock.word, dart] using hexpanded
theorem targetTokens_allClassified {n : ℕ}
    {tokens : MarkedWord n}
    (closure : MarkedBoundaryClosure tokens)
    (classified : AllClassified tokens) :
    AllClassified closure.targetTokens := by
  have displayed :=
    classified.of_isRotated closure.rotated
  have tailClassified :
      AllClassified closure.tailTokens := by
    intro token htoken
    exact displayed token (by simp [htoken])
  rw [targetTokens,
    allClassified_cons]
  exact ⟨trivial, tailClassified⟩
theorem carrier_not_mem_tail {n : ℕ}
    {tokens : MarkedWord n}
    (closure : MarkedBoundaryClosure tokens)
    (separated : IsSeparated tokens)
    (valid :
      (oneFace
        (expand tokens)).IsSurfaceValid) :
    closure.carrier ∉
      (expand closure.tailTokens).map
        edgeOfDart := by
  have separatedDisplayed :=
    separated.of_isRotated closure.rotated
  have hcarrierResidual :
      closure.carrier ∈
        (residualDarts
          (.residual
              (dart closure.carrier
                closure.carrierNegative) ::
            .extracted
              (.boundary closure.hole
                closure.holeNegative) ::
            .residual
              (dart closure.carrier
                (!closure.carrierNegative)) ::
            closure.tailTokens)).map edgeOfDart := by
    simp
  have hcarrierProtected :=
    separatedDisplayed.not_mem_protected_of_mem_residual
      closure.carrier hcarrierResidual
  have hcarrierHole : closure.carrier ≠ closure.hole := by
    intro heq
    apply hcarrierProtected
    simp [heq, ExtractedBlock.edges]
  have hcount :=
    (closure.expand_isRotated_target.map
      edgeOfDart).perm.count_eq closure.carrier
  have hmultiplicity := valid.2.2.2 closure.carrier
  rw [oneFace_edgeMultiplicity] at hmultiplicity
  simp only [expand_cons,
    word_completed,
    CompletedBlock.word, boundaryLoopWord,
    List.map_append, List.map_cons, List.map_nil,
    edgeOfDart_dart, List.count_append,
    List.count_cons, List.count_nil,
    beq_self_eq_true, if_true,
    targetTokens] at hcount
  simp [hcarrierHole.symm] at hcount
  intro htail
  have hpositive :
      0 <
        ((expand closure.tailTokens).map
          edgeOfDart).count closure.carrier :=
    List.count_pos_iff.mpr htail
  omega
theorem targetTokens_isSeparated {n : ℕ}
    {tokens : MarkedWord n}
    (closure : MarkedBoundaryClosure tokens)
    (separated : IsSeparated tokens)
    (valid :
      (oneFace
        (expand tokens)).IsSurfaceValid) :
    IsSeparated closure.targetTokens := by
  have separatedDisplayed :=
    separated.of_isRotated closure.rotated
  have hcarrierTail :=
    closure.carrier_not_mem_tail separated valid
  rw [IsSeparated,
    List.disjoint_left]
  intro e heResidual heProtected
  have heResidualTail :
      e ∈
        (residualDarts
          closure.tailTokens).map edgeOfDart := by
    simpa [targetTokens] using heResidual
  have heExpandedTail :
      e ∈
        (expand
          closure.tailTokens).map edgeOfDart :=
    (mem_map_edgeOfDart_expand_iff
      closure.tailTokens e).mpr (Or.inl heResidualTail)
  simp only [targetTokens,
    protectedEdges_cons,
    extractedEdges_completed,
    CompletedBlock.edges,
    List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at heProtected
  rcases heProtected with heBoundary | heProtectedTail
  · rcases heBoundary with rfl | rfl | rfl
    · exact hcarrierTail heExpandedTail
    · apply (List.disjoint_left.mp separatedDisplayed)
      · simp only [residualDarts_cons,
          residualWord_residual,
          residualWord_extracted,
          List.singleton_append, List.nil_append,
          List.map_cons, edgeOfDart_dart,
          List.mem_cons]
        exact Or.inr (Or.inr heResidualTail)
      · simp [protectedEdges_cons,
          extractedEdges_residual,
          extractedEdges_extracted,
          ExtractedBlock.edges]
    · exact hcarrierTail heExpandedTail
  · apply (List.disjoint_left.mp separatedDisplayed)
    · simp only [residualDarts_cons,
        residualWord_residual,
        residualWord_extracted,
        List.singleton_append, List.nil_append,
        List.map_cons, edgeOfDart_dart,
        List.mem_cons]
      exact Or.inr (Or.inr heResidualTail)
    · simpa only [protectedEdges_cons,
        extractedEdges_residual,
        extractedEdges_extracted,
        ExtractedBlock.edges, List.nil_append,
        List.singleton_append, List.mem_cons] using
          Or.inr heProtectedTail
theorem targetTokens_protectedNames_nodup {n : ℕ}
    {tokens : MarkedWord n}
    (closure : MarkedBoundaryClosure tokens)
    (separated : IsSeparated tokens)
    (valid :
      (oneFace
        (expand tokens)).IsSurfaceValid)
    (nodup :
      (protectedNames tokens).Nodup) :
    (protectedNames
      closure.targetTokens).Nodup := by
  have displayedNodup :
      (protectedNames
        (.residual
            (dart closure.carrier closure.carrierNegative) ::
          .extracted
              (.boundary closure.hole closure.holeNegative) ::
          .residual
              (dart closure.carrier
                (!closure.carrierNegative)) ::
          closure.tailTokens)).Nodup :=
    (protectedNames_isRotated
      closure.rotated).nodup_iff.mp nodup
  have sourceFacts :
      closure.hole ∉
          protectedNames closure.tailTokens ∧
        (protectedNames
          closure.tailTokens).Nodup := by
    simpa [ExtractedBlock.edges] using displayedNodup
  have hcarrierHole : closure.carrier ≠ closure.hole := by
    intro heq
    have separatedDisplayed :=
      separated.of_isRotated closure.rotated
    exact
      (List.disjoint_left.mp separatedDisplayed)
        (a := closure.carrier)
        (by simp)
        (by simp [heq, ExtractedBlock.edges])
  have hcarrierTail :
      closure.carrier ∉
        protectedNames
          closure.tailTokens := by
    intro hmem
    apply closure.carrier_not_mem_tail separated valid
    apply
      (mem_map_edgeOfDart_expand_iff
        closure.tailTokens closure.carrier).mpr
    exact Or.inr
      ((mem_protectedNames_iff_mem_protectedEdges
        closure.tailTokens closure.carrier).mp hmem)
  simpa [targetTokens, CompletedBlock.names,
    List.nodup_cons, hcarrierHole, hcarrierTail] using
      sourceFacts
end MarkedBoundaryClosure
structure MarkedBoundaryAtomRotate {n : ℕ}
    (tokens : MarkedWord n) where
  carrier : Fin n
  hole : Fin n
  carrierNegative : Bool
  holeNegative : Bool
  insideTokens : MarkedWord n
  outsideTokens : MarkedWord n
  rotated :
    tokens.IsRotated
      (.residual (dart carrier carrierNegative) ::
        .extracted (.boundary hole holeNegative) ::
        insideTokens ++
        .residual (dart carrier (!carrierNegative)) ::
        outsideTokens)
  residual_inside :
    residualDarts insideTokens = []
  carrier_ne_hole : carrier ≠ hole
  carrier_not_mem_inside :
    carrier ∉
      (expand insideTokens).map edgeOfDart
  carrier_not_mem_outside :
    carrier ∉
      (expand outsideTokens).map edgeOfDart
namespace MarkedBoundaryAtomRotate
def targetTokens {n : ℕ}
    {tokens : MarkedWord n}
    (step : MarkedBoundaryAtomRotate tokens) :
    MarkedWord n :=
  .residual (dart step.carrier step.carrierNegative) ::
    step.insideTokens ++
    .extracted (.boundary step.hole step.holeNegative) ::
    .residual (dart step.carrier
      (!step.carrierNegative)) ::
    step.outsideTokens
theorem perm_targetTokens {n : ℕ}
    {tokens : MarkedWord n}
    (step : MarkedBoundaryAtomRotate tokens) :
    tokens.Perm step.targetTokens := by
  let raw : ReductionToken n :=
    .extracted (.boundary step.hole step.holeNegative)
  let suffix : MarkedWord n :=
    .residual
        (dart step.carrier (!step.carrierNegative)) ::
      step.outsideTokens
  have hmove :
      (raw :: step.insideTokens ++ suffix).Perm
        (step.insideTokens ++ raw :: suffix) := by
    have hswap :
        ([raw] ++ step.insideTokens).Perm
          (step.insideTokens ++ [raw]) :=
      List.perm_append_comm
    simpa [suffix, List.append_assoc] using
      hswap.append_right suffix
  apply step.rotated.perm.trans
  simpa [targetTokens, raw, suffix,
    List.append_assoc] using
      List.Perm.cons
        (.residual
          (dart step.carrier step.carrierNegative))
        hmove
theorem expand_isRotated_sourceWord {n : ℕ}
    {tokens : MarkedWord n}
    (step : MarkedBoundaryAtomRotate tokens) :
    (expand tokens).IsRotated
      (BoundaryAtomRotate.sourceWord
        step.carrier step.hole step.carrierNegative
        step.holeNegative
        (expand step.insideTokens)
        (expand step.outsideTokens)) := by
  simpa [BoundaryAtomRotate.sourceWord,
    expand_cons,
    expand_append,
    word_residual,
    word_extracted,
    ExtractedBlock.word, List.append_assoc] using
      expand_isRotated step.rotated
theorem expand_targetTokens {n : ℕ}
    {tokens : MarkedWord n}
    (step : MarkedBoundaryAtomRotate tokens) :
    expand step.targetTokens =
      BoundaryAtomRotate.targetWord
        step.carrier step.hole step.carrierNegative
        step.holeNegative
        (expand step.insideTokens)
        (expand step.outsideTokens) := by
  simp [targetTokens, BoundaryAtomRotate.targetWord,
    expand_cons,
    expand_append,
    word_residual,
    word_extracted,
    ExtractedBlock.word]
theorem targetTokens_isSeparated {n : ℕ}
    {tokens : MarkedWord n}
    (step : MarkedBoundaryAtomRotate tokens)
    (separated : IsSeparated tokens) :
    IsSeparated step.targetTokens :=
  separated.of_perm step.perm_targetTokens
theorem targetTokens_allClassified {n : ℕ}
    {tokens : MarkedWord n}
    (step : MarkedBoundaryAtomRotate tokens)
    (classified : AllClassified tokens) :
    AllClassified step.targetTokens :=
  classified.of_perm step.perm_targetTokens
theorem targetTokens_protectedNames_nodup {n : ℕ}
    {tokens : MarkedWord n}
    (step : MarkedBoundaryAtomRotate tokens)
    (nodup :
      (protectedNames tokens).Nodup) :
    (protectedNames
      step.targetTokens).Nodup :=
  protectedNames_nodup_of_perm
    nodup step.perm_targetTokens
def targetPair {n : ℕ}
    {tokens : MarkedWord n}
    (step : MarkedBoundaryAtomRotate tokens) :
    MarkedResidualCancellablePair step.targetTokens where
  edge := step.carrier
  negativeFirst := step.carrierNegative
  betweenTokens :=
    step.insideTokens ++
      [.extracted
        (.boundary step.hole step.holeNegative)]
  tailTokens := step.outsideTokens
  rotated := by
    simpa [targetTokens, List.append_assoc] using
      (List.IsRotated.refl step.targetTokens)
  residual_between := by
    simp [step.residual_inside]
end MarkedBoundaryAtomRotate
structure MarkedBoundaryBlockCommute {n : ℕ}
    (tokens : MarkedWord n) where
  outer : Fin n
  carrier : Fin n
  hole : Fin n
  outerNegative : Bool
  carrierNegative : Bool
  holeNegative : Bool
  insideTokens : MarkedWord n
  outsideTokens : MarkedWord n
  rotated :
    tokens.IsRotated
      (.residual (dart outer outerNegative) ::
        .completed (.boundary carrier hole
          carrierNegative holeNegative) ::
        insideTokens ++
        .residual (dart outer (!outerNegative)) ::
        outsideTokens)
  carrier_ne_hole : carrier ≠ hole
  carrier_ne_outer : carrier ≠ outer
  carrier_not_mem_inside :
    carrier ∉
      (expand insideTokens).map edgeOfDart
  carrier_not_mem_outside :
    carrier ∉
      (expand outsideTokens).map edgeOfDart
namespace MarkedBoundaryBlockCommute
def targetTokens {n : ℕ}
    {tokens : MarkedWord n}
    (commute : MarkedBoundaryBlockCommute tokens) :
    MarkedWord n :=
  .completed (.boundary commute.carrier commute.hole
      commute.carrierNegative commute.holeNegative) ::
    .residual (dart commute.outer commute.outerNegative) ::
    commute.insideTokens ++
    .residual (dart commute.outer
      (!commute.outerNegative)) ::
    commute.outsideTokens
theorem perm_targetTokens {n : ℕ}
    {tokens : MarkedWord n}
    (commute : MarkedBoundaryBlockCommute tokens) :
    tokens.Perm commute.targetTokens := by
  apply commute.rotated.perm.trans
  simpa [targetTokens] using
    (List.Perm.swap
      (.residual
        (dart commute.outer commute.outerNegative))
      (.completed
        (.boundary commute.carrier commute.hole
          commute.carrierNegative commute.holeNegative))
      (commute.insideTokens ++
        .residual
          (dart commute.outer
            (!commute.outerNegative)) ::
        commute.outsideTokens)).symm
theorem expand_isRotated_sourceWord {n : ℕ}
    {tokens : MarkedWord n}
    (commute : MarkedBoundaryBlockCommute tokens) :
    (expand tokens).IsRotated
      (if commute.carrierNegative then
        BoundaryBlockCommute.negativeSourceWord
          commute.outer commute.carrier commute.hole
          commute.outerNegative commute.holeNegative
          (expand commute.insideTokens)
          (expand commute.outsideTokens)
      else
        BoundaryBlockCommute.sourceWord
          commute.outer commute.carrier commute.hole
          commute.outerNegative commute.holeNegative
          (expand commute.insideTokens)
          (expand commute.outsideTokens)) := by
  have hexpanded :=
    expand_isRotated commute.rotated
  cases hnegative : commute.carrierNegative <;>
    simpa [hnegative, BoundaryBlockCommute.sourceWord,
      BoundaryBlockCommute.negativeSourceWord,
      expand_cons,
      expand_append,
      word_residual,
      word_completed,
      CompletedBlock.word, List.append_assoc] using
      hexpanded
theorem expand_targetTokens {n : ℕ}
    {tokens : MarkedWord n}
    (commute : MarkedBoundaryBlockCommute tokens) :
    expand commute.targetTokens =
      if commute.carrierNegative then
        BoundaryBlockCommute.negativeTargetWord
          commute.outer commute.carrier commute.hole
          commute.outerNegative commute.holeNegative
          (expand commute.insideTokens)
          (expand commute.outsideTokens)
      else
        BoundaryBlockCommute.targetWord
          commute.outer commute.carrier commute.hole
          commute.outerNegative commute.holeNegative
          (expand commute.insideTokens)
          (expand commute.outsideTokens) := by
  cases hnegative : commute.carrierNegative <;>
    simp [targetTokens, hnegative,
      BoundaryBlockCommute.targetWord,
      BoundaryBlockCommute.negativeTargetWord,
      expand_cons,
      expand_append,
      word_residual,
      word_completed,
      CompletedBlock.word, List.append_assoc]
theorem targetTokens_isSeparated {n : ℕ}
    {tokens : MarkedWord n}
    (commute : MarkedBoundaryBlockCommute tokens)
    (separated : IsSeparated tokens) :
    IsSeparated commute.targetTokens :=
  separated.of_perm commute.perm_targetTokens
theorem targetTokens_allClassified {n : ℕ}
    {tokens : MarkedWord n}
    (commute : MarkedBoundaryBlockCommute tokens)
    (classified : AllClassified tokens) :
    AllClassified commute.targetTokens :=
  classified.of_perm commute.perm_targetTokens
theorem targetTokens_protectedNames_nodup {n : ℕ}
    {tokens : MarkedWord n}
    (commute : MarkedBoundaryBlockCommute tokens)
    (nodup :
      (protectedNames tokens).Nodup) :
    (protectedNames
      commute.targetTokens).Nodup :=
  protectedNames_nodup_of_perm
    nodup commute.perm_targetTokens
end MarkedBoundaryBlockCommute
structure MarkedCrosscapBlockCommute {n : ℕ}
    (tokens : MarkedWord n) where
  outer : Fin n
  carrier : Fin n
  outerNegative : Bool
  carrierNegative : Bool
  insideTokens : MarkedWord n
  outsideTokens : MarkedWord n
  rotated :
    tokens.IsRotated
      (.residual (dart outer outerNegative) ::
        .completed (.crosscap carrier carrierNegative) ::
        insideTokens ++
        .residual (dart outer (!outerNegative)) ::
        outsideTokens)
  carrier_ne_outer : carrier ≠ outer
  carrier_not_mem_inside :
    carrier ∉
      (expand insideTokens).map edgeOfDart
  carrier_not_mem_outside :
    carrier ∉
      (expand outsideTokens).map edgeOfDart
  outer_not_mem_inside :
    outer ∉
      (expand insideTokens).map edgeOfDart
  outer_not_mem_outside :
    outer ∉
      (expand outsideTokens).map edgeOfDart
namespace MarkedCrosscapBlockCommute
def targetTokens {n : ℕ}
    {tokens : MarkedWord n}
    (commute : MarkedCrosscapBlockCommute tokens) :
    MarkedWord n :=
  .completed (.crosscap commute.outer
      commute.outerNegative) ::
    .residual
      (dart commute.carrier
        (!commute.carrierNegative)) ::
    commute.insideTokens ++
    .residual
      (dart commute.carrier
        commute.carrierNegative) ::
    inverseSequence
      commute.outsideTokens
theorem expand_isRotated_sourceWord {n : ℕ}
    {tokens : MarkedWord n}
    (commute : MarkedCrosscapBlockCommute tokens) :
    (expand tokens).IsRotated
      (CrosscapBlockCommute.sourceWord
        commute.outer commute.carrier
        commute.outerNegative commute.carrierNegative
        (expand commute.insideTokens)
        (expand
          commute.outsideTokens)) := by
  have hexpanded :=
    expand_isRotated commute.rotated
  simpa [CrosscapBlockCommute.sourceWord,
    expand_cons,
    expand_append,
    word_residual,
    word_completed,
    CompletedBlock.word, List.append_assoc] using
    hexpanded
theorem expand_targetTokens {n : ℕ}
    {tokens : MarkedWord n}
    (commute : MarkedCrosscapBlockCommute tokens) :
    expand commute.targetTokens =
      CrosscapBlockCommute.targetWord
        commute.outer commute.carrier
        commute.outerNegative commute.carrierNegative
        (expand commute.insideTokens)
        (expand
          commute.outsideTokens) := by
  simp [targetTokens, CrosscapBlockCommute.targetWord,
    expand_cons,
    expand_append,
    word_residual,
    word_completed,
    CompletedBlock.word]
theorem targetTokens_allClassified {n : ℕ}
    {tokens : MarkedWord n}
    (commute : MarkedCrosscapBlockCommute tokens)
    (classified : AllClassified tokens) :
    AllClassified commute.targetTokens := by
  have displayed :=
    classified.of_isRotated commute.rotated
  have insideClassified :
      AllClassified
        commute.insideTokens := by
    intro token htoken
    exact displayed token (by simp [htoken])
  have outsideClassified :
      AllClassified
        commute.outsideTokens := by
    intro token htoken
    exact displayed token (by simp [htoken])
  intro token htoken
  simp only [targetTokens, List.mem_cons,
    List.mem_append] at htoken
  rcases htoken with (rfl | rfl | hinside) |
      rfl | houtside
  · trivial
  · trivial
  · exact insideClassified token hinside
  · trivial
  · exact outsideClassified.inverseSequence
      token houtside
theorem targetTokens_isSeparated {n : ℕ}
    {tokens : MarkedWord n}
    (commute : MarkedCrosscapBlockCommute tokens)
    (separated : IsSeparated tokens) :
    IsSeparated commute.targetTokens := by
  let displayedTokens :=
    .residual
        (dart commute.outer commute.outerNegative) ::
      .completed
        (.crosscap commute.carrier
          commute.carrierNegative) ::
      commute.insideTokens ++
      .residual
        (dart commute.outer
          (!commute.outerNegative)) ::
      commute.outsideTokens
  have separatedDisplayed :
      IsSeparated displayedTokens := by
    exact separated.of_isRotated commute.rotated
  rw [IsSeparated,
    List.disjoint_left]
  intro edge heResidual heProtected
  have hresidual :
      edge = commute.carrier ∨
        edge ∈
          (residualDarts
            commute.insideTokens).map edgeOfDart ∨
        edge ∈
          (residualDarts
            commute.outsideTokens).map edgeOfDart := by
    have hraw := heResidual
    simp only [targetTokens, List.cons_append, residualDarts_cons,
      residualWord_completed, residualWord_residual,
      residualDarts_append, residualDarts_inverseSequence,
      List.nil_append, List.map_cons, edgeOfDart_dart, List.map_append,
      map_edgeOfDart_inverseWord, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_reverse] at hraw
    rcases hraw with hcarrier | hinside |
        hcarrier | houtside
    · exact Or.inl hcarrier
    · rcases hinside with ⟨dart, hdart, rfl⟩
      exact Or.inr (Or.inl
        (List.mem_map.mpr ⟨dart, hdart, rfl⟩))
    · exact Or.inl hcarrier
    · rcases houtside with ⟨dart, hdart, rfl⟩
      exact Or.inr (Or.inr
        (List.mem_map.mpr ⟨dart, hdart, rfl⟩))
  have hprotected :
      edge = commute.outer ∨
        edge ∈
          protectedEdges
            commute.insideTokens ∨
        edge ∈
          protectedEdges
            commute.outsideTokens := by
    simpa [targetTokens, CompletedBlock.edges] using
      heProtected
  have sourceDisjoint
      (hresidual :
        edge ∈
            (residualDarts
              commute.insideTokens).map edgeOfDart ∨
          edge ∈
            (residualDarts
              commute.outsideTokens).map edgeOfDart)
      (hprotected :
        edge ∈
            protectedEdges
              commute.insideTokens ∨
          edge ∈
            protectedEdges
              commute.outsideTokens) :
      False := by
    have heDisplayedResidual :
        edge ∈
          (residualDarts
            displayedTokens).map edgeOfDart := by
      simp only [displayedTokens,
        residualDarts_cons,
        residualDarts_append,
        residualWord_residual,
        residualWord_completed,
        List.singleton_append, List.nil_append,
        List.map_cons, List.map_append,
        List.mem_cons, List.mem_append,
        edgeOfDart_dart]
      tauto
    have heDisplayedProtected :
        edge ∈
          protectedEdges
            displayedTokens := by
      simp only [displayedTokens,
        protectedEdges_cons,
        protectedEdges_append,
        extractedEdges_residual,
        extractedEdges_completed,
        CompletedBlock.edges,
        List.nil_append, List.singleton_append,
        List.mem_cons, List.mem_append]
      tauto
    exact (List.disjoint_left.mp separatedDisplayed)
      heDisplayedResidual heDisplayedProtected
  rcases hresidual with rfl | hresidual
  · rcases hprotected with hcarrierOuter |
        hcarrierProtected
    · exact commute.carrier_ne_outer hcarrierOuter
    · rcases hcarrierProtected with hinside | houtside
      · exact commute.carrier_not_mem_inside
          ((mem_map_edgeOfDart_expand_iff
            commute.insideTokens commute.carrier).mpr
            (Or.inr hinside))
      · exact commute.carrier_not_mem_outside
          ((mem_map_edgeOfDart_expand_iff
            commute.outsideTokens commute.carrier).mpr
            (Or.inr houtside))
  · rcases hresidual with hinsideResidual |
        houtsideResidual
    · rcases hprotected with houter | hprotected
      · subst edge
        exact commute.outer_not_mem_inside
          ((mem_map_edgeOfDart_expand_iff
            commute.insideTokens commute.outer).mpr
            (Or.inl hinsideResidual))
      · rcases hprotected with hinsideProtected |
          houtsideProtected
        · exact sourceDisjoint
            (Or.inl hinsideResidual)
            (Or.inl hinsideProtected)
        · exact sourceDisjoint
            (Or.inl hinsideResidual)
            (Or.inr houtsideProtected)
    · rcases hprotected with houter | hprotected
      · subst edge
        exact commute.outer_not_mem_outside
          ((mem_map_edgeOfDart_expand_iff
            commute.outsideTokens commute.outer).mpr
            (Or.inl houtsideResidual))
      · rcases hprotected with hinsideProtected |
          houtsideProtected
        · exact sourceDisjoint
            (Or.inr houtsideResidual)
            (Or.inl hinsideProtected)
        · exact sourceDisjoint
            (Or.inr houtsideResidual)
            (Or.inr houtsideProtected)
theorem targetTokens_protectedNames_nodup {n : ℕ}
    {tokens : MarkedWord n}
    (commute : MarkedCrosscapBlockCommute tokens)
    (nodup :
      (protectedNames tokens).Nodup) :
    (protectedNames
      commute.targetTokens).Nodup := by
  let displayedTokens :=
    .residual
        (dart commute.outer commute.outerNegative) ::
      .completed
        (.crosscap commute.carrier
          commute.carrierNegative) ::
      commute.insideTokens ++
      .residual
        (dart commute.outer
          (!commute.outerNegative)) ::
      commute.outsideTokens
  have displayedNodup :
      (protectedNames
        displayedTokens).Nodup :=
    (protectedNames_isRotated
      commute.rotated).nodup_iff.mp nodup
  have oldTailNodup :
      (protectedNames
          commute.insideTokens ++
        protectedNames
          commute.outsideTokens).Nodup := by
    have sourceFacts :
        (commute.carrier ::
          (protectedNames
              commute.insideTokens ++
            protectedNames
              commute.outsideTokens)).Nodup := by
      simpa [displayedTokens,
        CompletedBlock.names, List.append_assoc] using
          displayedNodup
    exact sourceFacts.tail
  have suffixPerm :
      (protectedNames
          commute.insideTokens ++
        protectedNames
          (inverseSequence
            commute.outsideTokens)).Perm
      (protectedNames
          commute.insideTokens ++
        protectedNames
          commute.outsideTokens) :=
    List.Perm.append (List.Perm.refl _)
      (protectedNames_inverseSequence_perm
        commute.outsideTokens)
  have suffixNodup :=
    suffixPerm.nodup_iff.mpr oldTailNodup
  have houterSuffix :
      commute.outer ∉
        protectedNames
            commute.insideTokens ++
          protectedNames
            (inverseSequence
              commute.outsideTokens) := by
    rw [List.mem_append, not_or]
    refine ⟨?_, ?_⟩
    · intro hmem
      apply commute.outer_not_mem_inside
      apply
        (mem_map_edgeOfDart_expand_iff
          commute.insideTokens commute.outer).mpr
      exact Or.inr
        ((mem_protectedNames_iff_mem_protectedEdges
          commute.insideTokens commute.outer).mp hmem)
    · intro hmem
      have houtsideNames :
          commute.outer ∈
            protectedNames
              commute.outsideTokens :=
        (protectedNames_inverseSequence_perm
          commute.outsideTokens).mem_iff.mp hmem
      apply commute.outer_not_mem_outside
      apply
        (mem_map_edgeOfDart_expand_iff
          commute.outsideTokens commute.outer).mpr
      exact Or.inr
        ((mem_protectedNames_iff_mem_protectedEdges
          commute.outsideTokens commute.outer).mp
            houtsideNames)
  simpa [targetTokens, CompletedBlock.names,
    List.append_assoc] using
      (List.nodup_cons.mpr
        ⟨houterSuffix, suffixNodup⟩)
end MarkedCrosscapBlockCommute
structure MarkedHandleBlockCommute {n : ℕ}
    (tokens : MarkedWord n) where
  outer : Fin n
  first : Fin n
  second : Fin n
  outerNegative : Bool
  insideTokens : MarkedWord n
  outsideTokens : MarkedWord n
  rotated :
    tokens.IsRotated
      (.residual (dart outer outerNegative) ::
        .completed (.handle first second) ::
        insideTokens ++
        .residual (dart outer (!outerNegative)) ::
        outsideTokens)
  first_ne_second : first ≠ second
  first_ne_outer : first ≠ outer
  second_ne_outer : second ≠ outer
  first_not_mem_inside :
    first ∉
      (expand insideTokens).map edgeOfDart
  first_not_mem_outside :
    first ∉
      (expand outsideTokens).map edgeOfDart
  second_not_mem_inside :
    second ∉
      (expand insideTokens).map edgeOfDart
  second_not_mem_outside :
    second ∉
      (expand outsideTokens).map edgeOfDart
  outer_not_mem_inside :
    outer ∉
      (expand insideTokens).map edgeOfDart
  outer_not_mem_outside :
    outer ∉
      (expand outsideTokens).map edgeOfDart
namespace MarkedHandleBlockCommute
def targetTokens {n : ℕ}
    {tokens : MarkedWord n}
    (commute : MarkedHandleBlockCommute tokens) :
    MarkedWord n :=
  .completed (.handle commute.first
      commute.second) ::
    .residual
      (dart commute.outer commute.outerNegative) ::
    commute.insideTokens ++
    .residual
      (dart commute.outer (!commute.outerNegative)) ::
    commute.outsideTokens
theorem perm_targetTokens {n : ℕ}
    {tokens : MarkedWord n}
    (commute : MarkedHandleBlockCommute tokens) :
    tokens.Perm commute.targetTokens := by
  apply commute.rotated.perm.trans
  simpa [targetTokens] using
    (List.Perm.swap
      (.residual
        (dart commute.outer commute.outerNegative))
      (.completed
        (.handle commute.first commute.second))
      (commute.insideTokens ++
        .residual
          (dart commute.outer
            (!commute.outerNegative)) ::
        commute.outsideTokens)).symm
theorem expand_isRotated_sourceWord {n : ℕ}
    {tokens : MarkedWord n}
    (commute : MarkedHandleBlockCommute tokens) :
    (expand tokens).IsRotated
      (HandleBlockCommute.sourceWord
        commute.outer commute.first commute.second
        commute.outerNegative
        (expand commute.insideTokens)
        (expand
          commute.outsideTokens)) := by
  have hexpanded :=
    expand_isRotated commute.rotated
  cases hnegative : commute.outerNegative <;>
    simpa [HandleBlockCommute.sourceWord,
      HandleBlockCommute.positiveSourceWord,
      HandleBlockCommute.negativeSourceWord,
      hnegative, expand_cons,
      expand_append,
      word_residual,
      word_completed,
      CompletedBlock.word, dart,
      List.append_assoc] using hexpanded
theorem expand_targetTokens {n : ℕ}
    {tokens : MarkedWord n}
    (commute : MarkedHandleBlockCommute tokens) :
    expand commute.targetTokens =
      HandleBlockCommute.targetWord
        commute.outer commute.first commute.second
        commute.outerNegative
        (expand commute.insideTokens)
        (expand
          commute.outsideTokens) := by
  cases hnegative : commute.outerNegative <;>
    simp [targetTokens, HandleBlockCommute.targetWord,
      HandleBlockCommute.positiveTargetWord,
      HandleBlockCommute.negativeTargetWord,
      hnegative, expand_cons,
      expand_append,
      word_residual,
      word_completed,
      CompletedBlock.word, dart]
theorem targetTokens_isSeparated {n : ℕ}
    {tokens : MarkedWord n}
    (commute : MarkedHandleBlockCommute tokens)
    (separated : IsSeparated tokens) :
    IsSeparated commute.targetTokens :=
  separated.of_perm commute.perm_targetTokens
theorem targetTokens_allClassified {n : ℕ}
    {tokens : MarkedWord n}
    (commute : MarkedHandleBlockCommute tokens)
    (classified : AllClassified tokens) :
    AllClassified commute.targetTokens :=
  classified.of_perm commute.perm_targetTokens
theorem targetTokens_protectedNames_nodup {n : ℕ}
    {tokens : MarkedWord n}
    (commute : MarkedHandleBlockCommute tokens)
    (nodup :
      (protectedNames tokens).Nodup) :
    (protectedNames
      commute.targetTokens).Nodup :=
  protectedNames_nodup_of_perm
    nodup commute.perm_targetTokens
end MarkedHandleBlockCommute
structure MarkedBoundaryPairContraction {n : ℕ}
    (tokens : MarkedWord (n + 1)) where
  first : Fin (n + 1)
  second : Fin (n + 1)
  firstNegative : Bool
  secondNegative : Bool
  tailTokens : MarkedWord (n + 1)
  rotated :
    tokens.IsRotated
      ([.extracted
          (.boundary first firstNegative),
        .extracted
          (.boundary second secondNegative)] ++
        tailTokens)
  first_ne_second : first ≠ second
  first_not_mem_tail :
    first ∉
      (expand tailTokens).map edgeOfDart
  second_not_mem_tail :
    second ∉
      (expand tailTokens).map edgeOfDart
namespace MarkedBoundaryPairContraction
def ofRotatedOfProtectedNodup {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (first second : Fin (n + 1))
    (firstNegative secondNegative : Bool)
    (tailTokens : MarkedWord (n + 1))
    (rotated :
      tokens.IsRotated
        ([.extracted (.boundary first firstNegative),
          .extracted (.boundary second secondNegative)] ++
          tailTokens))
    (separated : IsSeparated tokens)
    (protectedNodup :
      (protectedNames tokens).Nodup) :
    MarkedBoundaryPairContraction tokens := by
  let displayedTokens :=
    [.extracted (.boundary first firstNegative),
      .extracted (.boundary second secondNegative)] ++
      tailTokens
  have separatedDisplayed :
      IsSeparated displayedTokens :=
    separated.of_isRotated rotated
  have protectedNodupDisplayed :
      (protectedNames displayedTokens).Nodup :=
    (protectedNames_isRotated
      rotated).nodup_iff.mp protectedNodup
  have protectedFacts :
      first ≠ second ∧
        first ∉ protectedNames tailTokens ∧
        second ∉ protectedNames tailTokens := by
    have facts :
        (first ≠ second ∧
          first ∉ protectedNames tailTokens) ∧
        second ∉ protectedNames tailTokens ∧
          (protectedNames tailTokens).Nodup := by
      simpa [displayedTokens, ExtractedBlock.edges] using
        protectedNodupDisplayed
    exact ⟨facts.1.1, facts.1.2, facts.2.1⟩
  have not_mem_tail (edge : Fin (n + 1))
      (headProtected :
        edge ∈
          protectedEdges displayedTokens)
      (tailProtected :
        edge ∉ protectedNames tailTokens) :
      edge ∉
        (expand tailTokens).map edgeOfDart := by
    rw [mem_map_edgeOfDart_expand_iff,
      not_or]
    refine ⟨?_, ?_⟩
    · intro residualTail
      exact (List.disjoint_left.mp separatedDisplayed)
        (by
          change edge ∈
          (residualDarts
            tailTokens).map edgeOfDart
          exact residualTail)
        headProtected
    · intro hprotected
      apply tailProtected
      exact
        (mem_protectedNames_iff_mem_protectedEdges
          tailTokens edge).mpr hprotected
  exact
    { first := first
      second := second
      firstNegative := firstNegative
      secondNegative := secondNegative
      tailTokens := tailTokens
      rotated := rotated
      first_ne_second := protectedFacts.1
      first_not_mem_tail :=
        not_mem_tail first
          (by simp [displayedTokens,
            ExtractedBlock.edges])
          protectedFacts.2.1
      second_not_mem_tail :=
        not_mem_tail second
          (by simp [displayedTokens,
            ExtractedBlock.edges])
          protectedFacts.2.2 }
def targetTokens {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (contraction : MarkedBoundaryPairContraction tokens) :
    MarkedWord n :=
  .extracted
      (.boundary
        (Cancellation.lowerEdge
          contraction.second contraction.first
          contraction.first_ne_second)
        false) ::
    lowerTokensAvoiding
      contraction.second contraction.tailTokens
      contraction.second_not_mem_tail
theorem expand_isRotated_sourceWord {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (contraction : MarkedBoundaryPairContraction tokens) :
    (expand tokens).IsRotated
      (BoundaryPairContraction.sourceWord
        contraction.first contraction.second
        contraction.firstNegative
        contraction.secondNegative
        (expand
          contraction.tailTokens)) := by
  have hexpanded :=
    expand_isRotated
      contraction.rotated
  simpa [BoundaryPairContraction.sourceWord,
    expand_cons,
    expand_append,
    word_extracted,
    ExtractedBlock.word, List.append_assoc] using
    hexpanded
theorem expand_targetTokens {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (contraction : MarkedBoundaryPairContraction tokens) :
    expand contraction.targetTokens =
      BoundaryPairContraction.targetWord
        contraction.first contraction.second
        contraction.first_ne_second
        (expand
          contraction.tailTokens) := by
  simp [targetTokens,
    BoundaryPairContraction.targetWord,
    expand_cons,
    word_extracted,
    ExtractedBlock.word,
    expand_lowerTokensAvoiding,
    dart]
theorem targetTokens_allClassified {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (contraction : MarkedBoundaryPairContraction tokens)
    (classified : AllClassified tokens) :
    AllClassified
      contraction.targetTokens := by
  have displayed :=
    classified.of_isRotated contraction.rotated
  have tailClassified :
      AllClassified
        contraction.tailTokens := by
    intro token htoken
    exact displayed token (by simp [htoken])
  rw [targetTokens,
    allClassified_cons]
  exact
    ⟨trivial,
      tailClassified.lowerTokensAvoiding
        contraction.second contraction.tailTokens
        contraction.second_not_mem_tail⟩
theorem targetTokens_isSeparated {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (contraction : MarkedBoundaryPairContraction tokens)
    (separated : IsSeparated tokens) :
    IsSeparated
      contraction.targetTokens := by
  let displayedTokens :=
    [.extracted
        (.boundary contraction.first
          contraction.firstNegative),
      .extracted
        (.boundary contraction.second
          contraction.secondNegative)] ++
      contraction.tailTokens
  have separatedDisplayed :
      IsSeparated displayedTokens :=
    separated.of_isRotated contraction.rotated
  have tailSeparated :
      IsSeparated
        contraction.tailTokens := by
    rw [IsSeparated,
      List.disjoint_left]
    intro edge heResidual heProtected
    have heDisplayedResidual :
        edge ∈
          (residualDarts
            displayedTokens).map edgeOfDart := by
      change edge ∈
        (residualDarts
          contraction.tailTokens).map edgeOfDart
      exact heResidual
    have heDisplayedProtected :
        edge ∈
          protectedEdges
            displayedTokens := by
      change edge ∈
        [contraction.first, contraction.second] ++
          protectedEdges
            contraction.tailTokens
      exact List.mem_append_right _ heProtected
    exact (List.disjoint_left.mp separatedDisplayed)
      heDisplayedResidual heDisplayedProtected
  let loweredTail :=
    lowerTokensAvoiding
      contraction.second contraction.tailTokens
      contraction.second_not_mem_tail
  have loweredTailSeparated :
      IsSeparated loweredTail :=
    tailSeparated.lowerTokensAvoiding
      contraction.second contraction.tailTokens
      contraction.second_not_mem_tail
  rw [IsSeparated,
    List.disjoint_left]
  intro edge heResidual heProtected
  have heTailResidual :
      edge ∈
        (residualDarts
          loweredTail).map edgeOfDart := by
    simpa [targetTokens, loweredTail] using heResidual
  have heProtectedCases :
      edge =
          Cancellation.lowerEdge
            contraction.second contraction.first
            contraction.first_ne_second ∨
        edge ∈
          protectedEdges
            loweredTail := by
    simpa [targetTokens, loweredTail,
      ExtractedBlock.edges] using heProtected
  rcases heProtectedCases with rfl | heTailProtected
  · have hfirstResidual :
        contraction.first ∈
          (residualDarts
            contraction.tailTokens).map edgeOfDart := by
      rw [←
        residualEdges_lowerTokensAvoiding_map_restoreEdge
          contraction.second contraction.tailTokens
          contraction.second_not_mem_tail]
      exact List.mem_map.mpr
        ⟨Cancellation.lowerEdge
            contraction.second contraction.first
            contraction.first_ne_second,
          heTailResidual,
          Cancellation.restoreEdge_lowerEdge
            contraction.second contraction.first
            contraction.first_ne_second⟩
    have hfirstDisplayedResidual :
        contraction.first ∈
          (residualDarts
            displayedTokens).map edgeOfDart := by
      change contraction.first ∈
        (residualDarts
          contraction.tailTokens).map edgeOfDart
      exact hfirstResidual
    have hfirstDisplayedProtected :
        contraction.first ∈
          protectedEdges
            displayedTokens := by
      simp [displayedTokens,
        ExtractedBlock.edges]
    exact (List.disjoint_left.mp separatedDisplayed)
      hfirstDisplayedResidual
      hfirstDisplayedProtected
  · exact
      (List.disjoint_left.mp loweredTailSeparated)
        heTailResidual heTailProtected
theorem targetTokens_protectedNames_nodup {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (contraction : MarkedBoundaryPairContraction tokens)
    (nodup :
      (protectedNames tokens).Nodup) :
    (protectedNames
      contraction.targetTokens).Nodup := by
  let displayedTokens :=
    [.extracted
        (.boundary contraction.first
          contraction.firstNegative),
      .extracted
        (.boundary contraction.second
          contraction.secondNegative)] ++
      contraction.tailTokens
  have displayedNodup :
      (protectedNames
        displayedTokens).Nodup :=
    (protectedNames_isRotated
      contraction.rotated).nodup_iff.mp nodup
  have sourceFacts :
      contraction.first ∉
          protectedNames
            contraction.tailTokens ∧
        (protectedNames
          contraction.tailTokens).Nodup := by
    have allFacts :
        contraction.first ≠ contraction.second ∧
          contraction.first ∉
            protectedNames
              contraction.tailTokens ∧
          contraction.second ∉
            protectedNames
              contraction.tailTokens ∧
          (protectedNames
            contraction.tailTokens).Nodup := by
      have facts :
          (contraction.first ≠ contraction.second ∧
            contraction.first ∉
              protectedNames
                contraction.tailTokens) ∧
          contraction.second ∉
              protectedNames
                contraction.tailTokens ∧
            (protectedNames
              contraction.tailTokens).Nodup := by
        simpa [displayedTokens,
          ExtractedBlock.edges] using displayedNodup
      exact
        ⟨facts.1.1, facts.1.2,
          facts.2.1, facts.2.2⟩
    exact ⟨allFacts.2.1, allFacts.2.2.2⟩
  let loweredTail :=
    lowerTokensAvoiding
      contraction.second contraction.tailTokens
      contraction.second_not_mem_tail
  have loweredTailNodup :
      (protectedNames loweredTail).Nodup :=
    protectedNames_nodup_lowerTokensAvoiding
      contraction.second contraction.tailTokens
      contraction.second_not_mem_tail sourceFacts.2
  rw [targetTokens]
  simp only [protectedNames_cons,
    extractedNames_extracted,
    ExtractedBlock.edges, List.singleton_append,
    List.nodup_cons]
  refine ⟨?_, loweredTailNodup⟩
  intro hlowered
  apply sourceFacts.1
  rw [←
    protectedNames_lowerTokensAvoiding_map_restoreEdge
      contraction.second contraction.tailTokens
      contraction.second_not_mem_tail]
  exact List.mem_map.mpr
    ⟨Cancellation.lowerEdge
        contraction.second contraction.first
        contraction.first_ne_second,
      hlowered,
      Cancellation.restoreEdge_lowerEdge
      contraction.second contraction.first
        contraction.first_ne_second⟩
theorem residualDarts_targetTokens_length_eq {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (contraction : MarkedBoundaryPairContraction tokens) :
    (residualDarts
      contraction.targetTokens).length =
        (residualDarts tokens).length := by
  have hsource :=
    (residualEdges_isRotated
      contraction.rotated).perm.length_eq
  have hsource' :
      (residualDarts tokens).length =
        (residualDarts
          contraction.tailTokens).length := by
    simpa using hsource
  have hlower :=
    residualDarts_length_lowerTokensAvoiding
      contraction.second contraction.tailTokens
      contraction.second_not_mem_tail
  rw [targetTokens]
  simp only [residualDarts_cons,
    residualWord_extracted,
    List.nil_append]
  exact hlower.trans hsource'.symm
end MarkedBoundaryPairContraction
namespace MarkedBoundaryBlockCommute
def targetPair {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (commute : MarkedBoundaryBlockCommute tokens)
    (residualInside :
      residualDarts
        commute.insideTokens = []) :
    MarkedResidualCancellablePair
      commute.targetTokens where
  edge := commute.outer
  negativeFirst := commute.outerNegative
  betweenTokens := commute.insideTokens
  tailTokens :=
    commute.outsideTokens ++
      [.completed
        (.boundary commute.carrier commute.hole
          commute.carrierNegative
          commute.holeNegative)]
  rotated := by
    simpa [targetTokens, List.append_assoc] using
      (List.isRotated_append
        (l :=
          [.completed
            (.boundary commute.carrier commute.hole
              commute.carrierNegative
              commute.holeNegative)])
        (l' :=
          .residual
              (dart commute.outer
                commute.outerNegative) ::
            commute.insideTokens ++
            .residual
              (dart commute.outer
                (!commute.outerNegative)) ::
            commute.outsideTokens))
  residual_between := residualInside
end MarkedBoundaryBlockCommute
namespace MarkedCrosscapBlockCommute
def targetPair {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (commute : MarkedCrosscapBlockCommute tokens)
    (residualInside :
      residualDarts
        commute.insideTokens = []) :
    MarkedResidualCancellablePair
      commute.targetTokens where
  edge := commute.carrier
  negativeFirst := !commute.carrierNegative
  betweenTokens := commute.insideTokens
  tailTokens :=
    inverseSequence
        commute.outsideTokens ++
      [.completed
        (.crosscap commute.outer
          commute.outerNegative)]
  rotated := by
    simpa [targetTokens, List.append_assoc] using
      (List.isRotated_append
        (l :=
          [.completed
            (.crosscap commute.outer
              commute.outerNegative)])
        (l' :=
          .residual
              (dart commute.carrier
                (!commute.carrierNegative)) ::
            commute.insideTokens ++
            .residual
              (dart commute.carrier
                commute.carrierNegative) ::
            inverseSequence
              commute.outsideTokens))
  residual_between := residualInside
end MarkedCrosscapBlockCommute
namespace MarkedHandleBlockCommute
def targetPair {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (commute : MarkedHandleBlockCommute tokens)
    (residualInside :
      residualDarts
        commute.insideTokens = []) :
    MarkedResidualCancellablePair
      commute.targetTokens where
  edge := commute.outer
  negativeFirst := commute.outerNegative
  betweenTokens := commute.insideTokens
  tailTokens :=
    commute.outsideTokens ++
      [.completed
        (.handle commute.first commute.second)]
  rotated := by
    simpa [targetTokens, List.append_assoc] using
      (List.isRotated_append
        (l :=
          [.completed
            (.handle commute.first commute.second)])
        (l' :=
          .residual
              (dart commute.outer
                commute.outerNegative) ::
            commute.insideTokens ++
            .residual
              (dart commute.outer
                (!commute.outerNegative)) ::
            commute.outsideTokens))
  residual_between := residualInside
end MarkedHandleBlockCommute
namespace MarkedResidualCancellablePair
theorem exists_betweenAtoms {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (classified : AllClassified tokens) :
    ∃ atoms : List (ProtectedAtom (n + 1)),
      pair.betweenTokens =
        atoms.map ofProtectedAtom := by
  have displayed :=
    classified.of_isRotated pair.rotated
  have betweenClassified :
      AllClassified pair.betweenTokens := by
    intro token htoken
    exact displayed token (by simp [htoken])
  exact
    exists_eq_map_ofProtectedAtom_of_allClassified_of_residualDarts_eq_nil
      pair.betweenTokens betweenClassified
      pair.residual_between
noncomputable def toBoundaryAtomRotateOfValid {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (hole : Fin (n + 1)) (holeNegative : Bool)
    (insideTokens : MarkedWord (n + 1))
    (hbetween :
      pair.betweenTokens =
        .extracted (.boundary hole holeNegative) ::
          insideTokens)
    (valid :
      (oneFace
        (expand tokens)).IsSurfaceValid) :
    MarkedBoundaryAtomRotate tokens := by
  have hfresh :=
    pair.edge_not_mem_between_and_tail valid
  have hcarrierHole : pair.edge ≠ hole := by
    intro heq
    apply hfresh.1
    rw [hbetween]
    simp [heq, ExtractedBlock.word]
  have hcarrierInside :
      pair.edge ∉
        (expand insideTokens).map
          edgeOfDart := by
    intro hmem
    apply hfresh.1
    rw [hbetween]
    simp [hmem]
  have hresidualInside :
      residualDarts insideTokens = [] := by
    have h := pair.residual_between
    rw [hbetween] at h
    simpa using h
  exact
    { carrier := pair.edge
      hole := hole
      carrierNegative := pair.negativeFirst
      holeNegative := holeNegative
      insideTokens := insideTokens
      outsideTokens := pair.tailTokens
      rotated := by
        simpa [hbetween] using pair.rotated
      residual_inside := hresidualInside
      carrier_ne_hole := hcarrierHole
      carrier_not_mem_inside := hcarrierInside
      carrier_not_mem_outside := hfresh.2 }
def toBoundaryPairContraction {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (first second : Fin (n + 1))
    (firstNegative secondNegative : Bool)
    (insideTokens : MarkedWord (n + 1))
    (hbetween :
      pair.betweenTokens =
        [.extracted (.boundary first firstNegative),
          .extracted (.boundary second secondNegative)] ++
          insideTokens)
    (separated : IsSeparated tokens)
    (protectedNodup :
      (protectedNames tokens).Nodup) :
    MarkedBoundaryPairContraction tokens := by
  let contractionTail :=
    insideTokens ++
      .residual
          (dart pair.edge (!pair.negativeFirst)) ::
        pair.tailTokens ++
          [.residual
            (dart pair.edge pair.negativeFirst)]
  have hrotated :
      tokens.IsRotated
        ([.extracted (.boundary first firstNegative),
          .extracted (.boundary second secondNegative)] ++
          contractionTail) := by
    apply pair.rotated.trans
    rw [hbetween]
    have hcycle :=
      List.isRotated_append
        (l :=
          [.residual
            (dart pair.edge pair.negativeFirst)])
        (l' :=
          [.extracted (.boundary first firstNegative),
            .extracted (.boundary second secondNegative)] ++
            insideTokens ++
              .residual
                  (dart pair.edge (!pair.negativeFirst)) ::
                pair.tailTokens)
    simpa [contractionTail,
      List.append_assoc] using hcycle
  exact
    MarkedBoundaryPairContraction.ofRotatedOfProtectedNodup
      first second firstNegative secondNegative
      contractionTail hrotated separated protectedNodup
noncomputable def boundaryContractionTargetPair {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (first second : Fin (n + 1))
    (firstNegative secondNegative : Bool)
    (insideTokens : MarkedWord (n + 1))
    (hbetween :
      pair.betweenTokens =
        [.extracted (.boundary first firstNegative),
          .extracted (.boundary second secondNegative)] ++
          insideTokens)
    (separated : IsSeparated tokens)
    (protectedNodup :
      (protectedNames tokens).Nodup) :
    MarkedResidualCancellablePair
      (pair.toBoundaryPairContraction first second
        firstNegative secondNegative insideTokens hbetween
        separated protectedNodup).targetTokens := by
  let step :=
    pair.toBoundaryPairContraction first second
      firstNegative secondNegative insideTokens hbetween
      separated protectedNodup
  have hsecondInside :
      second ∉
        (expand insideTokens).map
          edgeOfDart := by
    intro hmem
    apply step.second_not_mem_tail
    change second ∈
      (expand
        (insideTokens ++
          .residual
              (dart pair.edge (!pair.negativeFirst)) ::
            pair.tailTokens ++
              [.residual
                (dart pair.edge pair.negativeFirst)])).map
        edgeOfDart
    simp [hmem]
  have hsecondOutside :
      second ∉
        (expand pair.tailTokens).map
          edgeOfDart := by
    intro hmem
    apply step.second_not_mem_tail
    change second ∈
      (expand
        (insideTokens ++
          .residual
              (dart pair.edge (!pair.negativeFirst)) ::
            pair.tailTokens ++
              [.residual
                (dart pair.edge pair.negativeFirst)])).map
        edgeOfDart
    simp [hmem]
  have houterSecond : pair.edge ≠ second := by
    intro heq
    apply step.second_not_mem_tail
    change second ∈
      (expand
        (insideTokens ++
          .residual
              (dart pair.edge (!pair.negativeFirst)) ::
            pair.tailTokens ++
              [.residual
                (dart pair.edge pair.negativeFirst)])).map
        edgeOfDart
    simp [heq]
  let loweredInside :=
    lowerTokensAvoiding
      second insideTokens hsecondInside
  let loweredOutside :=
    lowerTokensAvoiding
      second pair.tailTokens hsecondOutside
  let loweredOuter :=
    Cancellation.lowerEdge second pair.edge
      houterSecond
  refine
    { edge := loweredOuter
      negativeFirst := pair.negativeFirst
      betweenTokens :=
        .extracted
            (.boundary
              (Cancellation.lowerEdge second first
                step.first_ne_second)
              false) ::
          loweredInside
      tailTokens := loweredOutside
      rotated := ?_
      residual_between := ?_ }
  · have hcycle :=
      List.isRotated_append
        (l :=
          [.extracted
              (.boundary
                (Cancellation.lowerEdge second first
                  step.first_ne_second)
                false)] ++
            loweredInside ++
              .residual
                  (dart loweredOuter
                    (!pair.negativeFirst)) ::
                loweredOutside)
        (l' :=
          [.residual
            (dart loweredOuter pair.negativeFirst)])
    change step.targetTokens.IsRotated _
    simpa [step, toBoundaryPairContraction,
      MarkedBoundaryPairContraction.ofRotatedOfProtectedNodup,
      MarkedBoundaryPairContraction.targetTokens,
      lowerTokensAvoiding_append,
      lowerTokensAvoiding,
      lowerAvoiding_residual_dart,
      loweredInside, loweredOutside, loweredOuter,
      List.append_assoc] using hcycle
  · have hinsideResidual :
        residualDarts insideTokens = [] := by
      have h := pair.residual_between
      rw [hbetween] at h
      simpa using h
    have hlowered :=
      residualEdges_lowerTokensAvoiding_map_restoreEdge
        second insideTokens hsecondInside
    change residualDarts loweredInside = []
    simpa [loweredInside, hinsideResidual] using hlowered
theorem boundaryContractionTargetPair_between_length_lt {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (first second : Fin (n + 1))
    (firstNegative secondNegative : Bool)
    (insideTokens : MarkedWord (n + 1))
    (hbetween :
      pair.betweenTokens =
        [.extracted (.boundary first firstNegative),
          .extracted (.boundary second secondNegative)] ++
          insideTokens)
    (separated : IsSeparated tokens)
    (protectedNodup :
      (protectedNames tokens).Nodup) :
    (pair.boundaryContractionTargetPair first second
        firstNegative secondNegative insideTokens hbetween
        separated protectedNodup).betweenTokens.length <
      pair.betweenTokens.length := by
  rw [hbetween]
  simp [boundaryContractionTargetPair]
def toBoundaryClosure {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (hole : Fin (n + 1)) (holeNegative : Bool)
    (hbetween :
      pair.betweenTokens =
        [.extracted (.boundary hole holeNegative)]) :
    MarkedBoundaryClosure tokens where
  carrier := pair.edge
  hole := hole
  carrierNegative := pair.negativeFirst
  holeNegative := holeNegative
  tailTokens := pair.tailTokens
  rotated := by
    simpa [hbetween] using pair.rotated
def toBoundaryBlockCommute {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (carrier hole : Fin (n + 1))
    (carrierNegative holeNegative : Bool)
    (insideTokens : MarkedWord (n + 1))
    (hbetween :
      pair.betweenTokens =
        .completed (.boundary carrier hole
          carrierNegative holeNegative) ::
        insideTokens)
    (hcarrierHole : carrier ≠ hole)
    (hcarrierOuter : carrier ≠ pair.edge)
    (hcarrierInside :
      carrier ∉
        (expand insideTokens).map
          edgeOfDart)
    (hcarrierOutside :
      carrier ∉
        (expand pair.tailTokens).map
          edgeOfDart) :
    MarkedBoundaryBlockCommute tokens where
  outer := pair.edge
  carrier := carrier
  hole := hole
  outerNegative := pair.negativeFirst
  carrierNegative := carrierNegative
  holeNegative := holeNegative
  insideTokens := insideTokens
  outsideTokens := pair.tailTokens
  rotated := by
    simpa [hbetween] using pair.rotated
  carrier_ne_hole := hcarrierHole
  carrier_ne_outer := hcarrierOuter
  carrier_not_mem_inside := hcarrierInside
  carrier_not_mem_outside := hcarrierOutside
private theorem not_mem_inside_and_outside_of_count_eq_two {n : ℕ}
    (edge : Fin n) (displayed inside outside : List (Fin n))
    (hcount : displayed.count edge = 2)
    (hsum : displayed.count edge = 2 + inside.count edge + outside.count edge) :
    edge ∉ inside ∧ edge ∉ outside := by
  constructor
  · intro hmem
    have hpositive : 0 < inside.count edge := List.count_pos_iff.mpr hmem
    omega
  · intro hmem
    have hpositive : 0 < outside.count edge := List.count_pos_iff.mpr hmem
    omega
private structure BoundaryBlockCommuteConditions {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (carrier hole : Fin (n + 1))
    (insideTokens : MarkedWord (n + 1)) : Prop where
  carrier_ne_hole : carrier ≠ hole
  carrier_ne_outer : carrier ≠ pair.edge
  carrier_not_mem_inside :
    carrier ∉ (expand insideTokens).map edgeOfDart
  carrier_not_mem_outside :
    carrier ∉ (expand pair.tailTokens).map edgeOfDart
private theorem boundaryBlockCommuteConditions_of_valid {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (carrier hole : Fin (n + 1))
    (carrierNegative holeNegative : Bool)
    (insideTokens : MarkedWord (n + 1))
    (hbetween :
      pair.betweenTokens =
        .completed (.boundary carrier hole carrierNegative holeNegative) :: insideTokens)
    (valid : (oneFace (expand tokens)).IsSurfaceValid) :
    BoundaryBlockCommuteConditions pair carrier hole insideTokens := by
  let displayed :=
    dart pair.edge pair.negativeFirst ::
      (CompletedBlock.boundary carrier hole carrierNegative holeNegative).word ++
      expand insideTokens ++
      dart pair.edge (!pair.negativeFirst) :: expand pair.tailTokens
  have hexpanded : (expand tokens).IsRotated displayed := by
    have h := expand_isRotated pair.rotated
    rw [hbetween] at h
    simpa [displayed, expand_cons, expand_append,
      word_residual, word_completed, List.append_assoc] using h
  have hmultiplicity := valid.2.2.2 carrier
  rw [oneFace_edgeMultiplicity] at hmultiplicity
  have hpermuted := (hexpanded.map edgeOfDart).perm.count_eq carrier
  have hcount : (displayed.map edgeOfDart).count carrier = 2 := by
    have hlower : 2 ≤ (displayed.map edgeOfDart).count carrier := by
      simp [displayed, CompletedBlock.word, boundaryLoopWord, List.count_cons]
      omega
    omega
  have hcarrierHole : carrier ≠ hole := by
    intro heq
    subst hole
    simp [displayed, CompletedBlock.word, boundaryLoopWord, List.count_cons] at hcount
    omega
  have hcarrierOuter : carrier ≠ pair.edge := by
    intro heq
    subst carrier
    simp [displayed, CompletedBlock.word, boundaryLoopWord, List.count_cons] at hcount
  have hsum :
      (displayed.map edgeOfDart).count carrier =
        2 + ((expand insideTokens).map edgeOfDart).count carrier +
          ((expand pair.tailTokens).map edgeOfDart).count carrier := by
    simp [displayed, CompletedBlock.word, boundaryLoopWord, hcarrierHole.symm,
      hcarrierOuter.symm]
    omega
  have hfresh := not_mem_inside_and_outside_of_count_eq_two carrier
    (displayed.map edgeOfDart) ((expand insideTokens).map edgeOfDart)
    ((expand pair.tailTokens).map edgeOfDart) hcount hsum
  exact ⟨hcarrierHole, hcarrierOuter, hfresh.1, hfresh.2⟩
noncomputable def toBoundaryBlockCommuteOfValid {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (carrier hole : Fin (n + 1))
    (carrierNegative holeNegative : Bool)
    (insideTokens : MarkedWord (n + 1))
    (hbetween :
      pair.betweenTokens =
        .completed (.boundary carrier hole
          carrierNegative holeNegative) ::
        insideTokens)
    (valid :
      (oneFace
        (expand tokens)).IsSurfaceValid) :
    MarkedBoundaryBlockCommute tokens := by
  let conditions := boundaryBlockCommuteConditions_of_valid pair carrier hole carrierNegative
    holeNegative insideTokens hbetween valid
  exact pair.toBoundaryBlockCommute carrier hole carrierNegative holeNegative insideTokens hbetween
    conditions.carrier_ne_hole conditions.carrier_ne_outer conditions.carrier_not_mem_inside
    conditions.carrier_not_mem_outside
@[simp]
private theorem toBoundaryBlockCommuteOfValid_insideTokens {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (carrier hole : Fin (n + 1)) (carrierNegative holeNegative : Bool)
    (insideTokens : MarkedWord (n + 1))
    (hbetween :
      pair.betweenTokens =
        .completed (.boundary carrier hole carrierNegative holeNegative) :: insideTokens)
    (valid : (oneFace (expand tokens)).IsSurfaceValid) :
    (pair.toBoundaryBlockCommuteOfValid carrier hole carrierNegative holeNegative insideTokens
      hbetween valid).insideTokens = insideTokens := rfl
@[simp]
private theorem toBoundaryBlockCommuteOfValid_outsideTokens {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (carrier hole : Fin (n + 1)) (carrierNegative holeNegative : Bool)
    (insideTokens : MarkedWord (n + 1))
    (hbetween :
      pair.betweenTokens =
        .completed (.boundary carrier hole carrierNegative holeNegative) :: insideTokens)
    (valid : (oneFace (expand tokens)).IsSurfaceValid) :
    (pair.toBoundaryBlockCommuteOfValid carrier hole carrierNegative holeNegative insideTokens
      hbetween valid).outsideTokens = pair.tailTokens := rfl
def toCrosscapBlockCommute {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (carrier : Fin (n + 1))
    (carrierNegative : Bool)
    (insideTokens : MarkedWord (n + 1))
    (hbetween :
      pair.betweenTokens =
        .completed (.crosscap carrier
          carrierNegative) ::
        insideTokens)
    (hcarrierOuter : carrier ≠ pair.edge)
    (hcarrierInside :
      carrier ∉
        (expand insideTokens).map
          edgeOfDart)
    (hcarrierOutside :
      carrier ∉
        (expand pair.tailTokens).map
          edgeOfDart)
    (houterInside :
      pair.edge ∉
        (expand insideTokens).map
          edgeOfDart)
    (houterOutside :
      pair.edge ∉
        (expand pair.tailTokens).map
          edgeOfDart) :
    MarkedCrosscapBlockCommute tokens where
  outer := pair.edge
  carrier := carrier
  outerNegative := pair.negativeFirst
  carrierNegative := carrierNegative
  insideTokens := insideTokens
  outsideTokens := pair.tailTokens
  rotated := by
    simpa [hbetween] using pair.rotated
  carrier_ne_outer := hcarrierOuter
  carrier_not_mem_inside := hcarrierInside
  carrier_not_mem_outside := hcarrierOutside
  outer_not_mem_inside := houterInside
  outer_not_mem_outside := houterOutside
private structure CrosscapBlockCommuteConditions {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (carrier : Fin (n + 1))
    (insideTokens : MarkedWord (n + 1)) : Prop where
  carrier_ne_outer : carrier ≠ pair.edge
  carrier_not_mem_inside :
    carrier ∉ (expand insideTokens).map edgeOfDart
  carrier_not_mem_outside :
    carrier ∉ (expand pair.tailTokens).map edgeOfDart
  outer_not_mem_inside :
    pair.edge ∉ (expand insideTokens).map edgeOfDart
  outer_not_mem_outside :
    pair.edge ∉ (expand pair.tailTokens).map edgeOfDart
private theorem crosscapBlockCommuteConditions_of_valid {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (carrier : Fin (n + 1)) (carrierNegative : Bool)
    (insideTokens : MarkedWord (n + 1))
    (hbetween :
      pair.betweenTokens = .completed (.crosscap carrier carrierNegative) :: insideTokens)
    (valid : (oneFace (expand tokens)).IsSurfaceValid) :
    CrosscapBlockCommuteConditions pair carrier insideTokens := by
  let displayed :=
    dart pair.edge pair.negativeFirst ::
      (CompletedBlock.crosscap carrier carrierNegative).word ++
      expand insideTokens ++
      dart pair.edge (!pair.negativeFirst) :: expand pair.tailTokens
  have hexpanded : (expand tokens).IsRotated displayed := by
    have h := expand_isRotated pair.rotated
    rw [hbetween] at h
    simpa [displayed, expand_cons, expand_append,
      word_residual, word_completed, List.append_assoc] using h
  have hvalidCount (edge : Fin (n + 1)) :
      (displayed.map edgeOfDart).count edge = 1 ∨
        (displayed.map edgeOfDart).count edge = 2 := by
    have hmultiplicity := valid.2.2.2 edge
    rw [oneFace_edgeMultiplicity] at hmultiplicity
    have hpermuted := (hexpanded.map edgeOfDart).perm.count_eq edge
    omega
  have hcarrierCount : (displayed.map edgeOfDart).count carrier = 2 := by
    have h := hvalidCount carrier
    have hlower : 2 ≤ (displayed.map edgeOfDart).count carrier := by
      simp [displayed, CompletedBlock.word, List.count_cons]
      omega
    omega
  have houterCount : (displayed.map edgeOfDart).count pair.edge = 2 := by
    have h := hvalidCount pair.edge
    have hlower : 2 ≤ (displayed.map edgeOfDart).count pair.edge := by
      simp [displayed, CompletedBlock.word, List.count_cons]
      omega
    omega
  have hcarrierOuter : carrier ≠ pair.edge := by
    intro heq
    subst carrier
    simp [displayed, CompletedBlock.word] at houterCount
  have hcarrierSum :
      (displayed.map edgeOfDart).count carrier =
        2 + ((expand insideTokens).map edgeOfDart).count carrier +
          ((expand pair.tailTokens).map edgeOfDart).count carrier := by
    simp [displayed, CompletedBlock.word, hcarrierOuter.symm]
    omega
  have houterSum :
      (displayed.map edgeOfDart).count pair.edge =
        2 + ((expand insideTokens).map edgeOfDart).count pair.edge +
          ((expand pair.tailTokens).map edgeOfDart).count pair.edge := by
    simp [displayed, CompletedBlock.word, hcarrierOuter]
    omega
  have hcarrierFresh := not_mem_inside_and_outside_of_count_eq_two carrier
    (displayed.map edgeOfDart) ((expand insideTokens).map edgeOfDart)
    ((expand pair.tailTokens).map edgeOfDart) hcarrierCount hcarrierSum
  have houterFresh := not_mem_inside_and_outside_of_count_eq_two pair.edge
    (displayed.map edgeOfDart) ((expand insideTokens).map edgeOfDart)
    ((expand pair.tailTokens).map edgeOfDart) houterCount houterSum
  exact ⟨hcarrierOuter, hcarrierFresh.1, hcarrierFresh.2, houterFresh.1, houterFresh.2⟩
noncomputable def toCrosscapBlockCommuteOfValid {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (carrier : Fin (n + 1))
    (carrierNegative : Bool)
    (insideTokens : MarkedWord (n + 1))
    (hbetween :
      pair.betweenTokens =
        .completed (.crosscap carrier
          carrierNegative) ::
        insideTokens)
    (valid :
      (oneFace
        (expand tokens)).IsSurfaceValid) :
    MarkedCrosscapBlockCommute tokens := by
  let conditions := crosscapBlockCommuteConditions_of_valid pair carrier carrierNegative
    insideTokens hbetween valid
  exact pair.toCrosscapBlockCommute carrier carrierNegative insideTokens hbetween
    conditions.carrier_ne_outer conditions.carrier_not_mem_inside
    conditions.carrier_not_mem_outside conditions.outer_not_mem_inside
    conditions.outer_not_mem_outside
@[simp]
private theorem toCrosscapBlockCommuteOfValid_insideTokens {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (carrier : Fin (n + 1)) (carrierNegative : Bool)
    (insideTokens : MarkedWord (n + 1))
    (hbetween :
      pair.betweenTokens = .completed (.crosscap carrier carrierNegative) :: insideTokens)
    (valid : (oneFace (expand tokens)).IsSurfaceValid) :
    (pair.toCrosscapBlockCommuteOfValid carrier carrierNegative insideTokens hbetween valid
      ).insideTokens = insideTokens := rfl
@[simp]
private theorem toCrosscapBlockCommuteOfValid_outsideTokens {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (carrier : Fin (n + 1)) (carrierNegative : Bool)
    (insideTokens : MarkedWord (n + 1))
    (hbetween :
      pair.betweenTokens = .completed (.crosscap carrier carrierNegative) :: insideTokens)
    (valid : (oneFace (expand tokens)).IsSurfaceValid) :
    (pair.toCrosscapBlockCommuteOfValid carrier carrierNegative insideTokens hbetween valid
      ).outsideTokens = pair.tailTokens := rfl
def toHandleBlockCommute {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (first second : Fin (n + 1))
    (insideTokens : MarkedWord (n + 1))
    (hbetween :
      pair.betweenTokens =
        .completed (.handle first second) ::
        insideTokens)
    (hfirstSecond : first ≠ second)
    (hfirstOuter : first ≠ pair.edge)
    (hsecondOuter : second ≠ pair.edge)
    (hfirstInside :
      first ∉
        (expand insideTokens).map
          edgeOfDart)
    (hfirstOutside :
      first ∉
        (expand pair.tailTokens).map
          edgeOfDart)
    (hsecondInside :
      second ∉
        (expand insideTokens).map
          edgeOfDart)
    (hsecondOutside :
      second ∉
        (expand pair.tailTokens).map
          edgeOfDart)
    (houterInside :
      pair.edge ∉
        (expand insideTokens).map
          edgeOfDart)
    (houterOutside :
      pair.edge ∉
        (expand pair.tailTokens).map
          edgeOfDart) :
    MarkedHandleBlockCommute tokens where
  outer := pair.edge
  first := first
  second := second
  outerNegative := pair.negativeFirst
  insideTokens := insideTokens
  outsideTokens := pair.tailTokens
  rotated := by
    simpa [hbetween] using pair.rotated
  first_ne_second := hfirstSecond
  first_ne_outer := hfirstOuter
  second_ne_outer := hsecondOuter
  first_not_mem_inside := hfirstInside
  first_not_mem_outside := hfirstOutside
  second_not_mem_inside := hsecondInside
  second_not_mem_outside := hsecondOutside
  outer_not_mem_inside := houterInside
  outer_not_mem_outside := houterOutside
private structure HandleBlockCommuteConditions {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (first second : Fin (n + 1))
    (insideTokens : MarkedWord (n + 1)) : Prop where
  first_ne_second : first ≠ second
  first_ne_outer : first ≠ pair.edge
  second_ne_outer : second ≠ pair.edge
  first_not_mem_inside : first ∉ (expand insideTokens).map edgeOfDart
  first_not_mem_outside : first ∉ (expand pair.tailTokens).map edgeOfDart
  second_not_mem_inside : second ∉ (expand insideTokens).map edgeOfDart
  second_not_mem_outside : second ∉ (expand pair.tailTokens).map edgeOfDart
  outer_not_mem_inside : pair.edge ∉ (expand insideTokens).map edgeOfDart
  outer_not_mem_outside : pair.edge ∉ (expand pair.tailTokens).map edgeOfDart
private theorem handleBlockCommuteConditions_of_valid {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (first second : Fin (n + 1))
    (insideTokens : MarkedWord (n + 1))
    (hbetween : pair.betweenTokens = .completed (.handle first second) :: insideTokens)
    (valid : (oneFace (expand tokens)).IsSurfaceValid) :
    HandleBlockCommuteConditions pair first second insideTokens := by
  let displayed :=
    dart pair.edge pair.negativeFirst ::
      (CompletedBlock.handle first second).word ++ expand insideTokens ++
      dart pair.edge (!pair.negativeFirst) :: expand pair.tailTokens
  have hexpanded : (expand tokens).IsRotated displayed := by
    have h := expand_isRotated pair.rotated
    rw [hbetween] at h
    simpa [displayed, expand_cons, expand_append,
      word_residual, word_completed, List.append_assoc] using h
  have hvalidCount (edge : Fin (n + 1)) :
      (displayed.map edgeOfDart).count edge = 1 ∨
        (displayed.map edgeOfDart).count edge = 2 := by
    have hmultiplicity := valid.2.2.2 edge
    rw [oneFace_edgeMultiplicity] at hmultiplicity
    have hpermuted := (hexpanded.map edgeOfDart).perm.count_eq edge
    omega
  have hfirstCount : (displayed.map edgeOfDart).count first = 2 := by
    have h := hvalidCount first
    have hlower : 2 ≤ (displayed.map edgeOfDart).count first := by
      simp [displayed, CompletedBlock.word, List.count_cons]
      omega
    omega
  have hsecondCount : (displayed.map edgeOfDart).count second = 2 := by
    have h := hvalidCount second
    have hlower : 2 ≤ (displayed.map edgeOfDart).count second := by
      simp [displayed, CompletedBlock.word, List.count_cons]
      omega
    omega
  have houterCount : (displayed.map edgeOfDart).count pair.edge = 2 := by
    have h := hvalidCount pair.edge
    have hlower : 2 ≤ (displayed.map edgeOfDart).count pair.edge := by
      simp [displayed, CompletedBlock.word, List.count_cons]
      omega
    omega
  have hfirstSecond : first ≠ second := by
    intro heq
    subst second
    simp [displayed, CompletedBlock.word, List.count_cons] at hfirstCount
    omega
  have hfirstOuter : first ≠ pair.edge := by
    intro heq
    subst first
    simp [displayed, CompletedBlock.word, hfirstSecond.symm] at houterCount
  have hsecondOuter : second ≠ pair.edge := by
    intro heq
    subst second
    simp [displayed, CompletedBlock.word, hfirstSecond] at houterCount
  have hfirstSum :
      (displayed.map edgeOfDart).count first =
        2 + ((expand insideTokens).map edgeOfDart).count first +
          ((expand pair.tailTokens).map edgeOfDart).count first := by
    simp [displayed, CompletedBlock.word, hfirstSecond.symm, hfirstOuter.symm]
    omega
  have hsecondSum :
      (displayed.map edgeOfDart).count second =
        2 + ((expand insideTokens).map edgeOfDart).count second +
          ((expand pair.tailTokens).map edgeOfDart).count second := by
    simp [displayed, CompletedBlock.word, hfirstSecond, hsecondOuter.symm]
    omega
  have houterSum :
      (displayed.map edgeOfDart).count pair.edge =
        2 + ((expand insideTokens).map edgeOfDart).count pair.edge +
          ((expand pair.tailTokens).map edgeOfDart).count pair.edge := by
    simp [displayed, CompletedBlock.word, hfirstOuter, hsecondOuter]
    omega
  have hfirstFresh := not_mem_inside_and_outside_of_count_eq_two first
    (displayed.map edgeOfDart) ((expand insideTokens).map edgeOfDart)
    ((expand pair.tailTokens).map edgeOfDart) hfirstCount hfirstSum
  have hsecondFresh := not_mem_inside_and_outside_of_count_eq_two second
    (displayed.map edgeOfDart) ((expand insideTokens).map edgeOfDart)
    ((expand pair.tailTokens).map edgeOfDart) hsecondCount hsecondSum
  have houterFresh := not_mem_inside_and_outside_of_count_eq_two pair.edge
    (displayed.map edgeOfDart) ((expand insideTokens).map edgeOfDart)
    ((expand pair.tailTokens).map edgeOfDart) houterCount houterSum
  exact ⟨hfirstSecond, hfirstOuter, hsecondOuter, hfirstFresh.1, hfirstFresh.2,
    hsecondFresh.1, hsecondFresh.2, houterFresh.1, houterFresh.2⟩
noncomputable def toHandleBlockCommuteOfValid {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (first second : Fin (n + 1))
    (insideTokens : MarkedWord (n + 1))
    (hbetween :
      pair.betweenTokens =
        .completed (.handle first second) ::
        insideTokens)
    (valid :
      (oneFace
        (expand tokens)).IsSurfaceValid) :
    MarkedHandleBlockCommute tokens := by
  let conditions :=
    handleBlockCommuteConditions_of_valid pair first second insideTokens hbetween valid
  exact pair.toHandleBlockCommute first second insideTokens hbetween conditions.first_ne_second
    conditions.first_ne_outer conditions.second_ne_outer conditions.first_not_mem_inside
    conditions.first_not_mem_outside conditions.second_not_mem_inside
    conditions.second_not_mem_outside conditions.outer_not_mem_inside
    conditions.outer_not_mem_outside
@[simp]
private theorem toHandleBlockCommuteOfValid_insideTokens {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (first second : Fin (n + 1))
    (insideTokens : MarkedWord (n + 1))
    (hbetween : pair.betweenTokens = .completed (.handle first second) :: insideTokens)
    (valid : (oneFace (expand tokens)).IsSurfaceValid) :
    (pair.toHandleBlockCommuteOfValid first second insideTokens hbetween valid).insideTokens =
      insideTokens := rfl
@[simp]
private theorem toHandleBlockCommuteOfValid_outsideTokens {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (first second : Fin (n + 1))
    (insideTokens : MarkedWord (n + 1))
    (hbetween : pair.betweenTokens = .completed (.handle first second) :: insideTokens)
    (valid : (oneFace (expand tokens)).IsSurfaceValid) :
    (pair.toHandleBlockCommuteOfValid first second insideTokens hbetween valid).outsideTokens =
      pair.tailTokens := rfl
inductive ClassifiedDisposition {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens) : Type
  | adjacent
      (between_eq : pair.betweenTokens = []) :
      ClassifiedDisposition pair
  | boundary
      (hole : Fin (n + 1)) (holeNegative : Bool)
      (between_eq :
        pair.betweenTokens =
          [.extracted (.boundary hole holeNegative)]) :
      ClassifiedDisposition pair
  | structured
      (first : ProtectedAtom (n + 1))
      (rest : List (ProtectedAtom (n + 1)))
      (between_eq :
        pair.betweenTokens =
          (first :: rest).map
            ofProtectedAtom) :
      ClassifiedDisposition pair
noncomputable def classifiedDisposition {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (classified : AllClassified tokens) :
    ClassifiedDisposition pair := by
  let witness := pair.exists_betweenAtoms classified
  have hatoms := Classical.choose_spec witness
  cases hatomsList : Classical.choose witness with
  | nil =>
      rw [hatomsList] at hatoms
      exact .adjacent (by simpa using hatoms)
  | cons first rest =>
      rw [hatomsList] at hatoms
      cases first with
      | boundary hole holeNegative =>
          cases rest with
          | nil =>
              exact .boundary hole holeNegative
                (by simpa [ofProtectedAtom] using hatoms)
          | cons second rest =>
              exact .structured
                (.boundary hole holeNegative)
                (second :: rest) hatoms
      | completed block =>
          exact .structured (.completed block) rest hatoms
end MarkedResidualCancellablePair
namespace ResidualDecomposition
end ResidualDecomposition
inductive OppositeArcStep {n : ℕ}
    (word : SignedWord n) {a : Fin n}
    (form : OppositeArcForm word a)
  | actionable (feature : ActionablePairReductionFeature word)
  | nested (b : Fin n) (inner : OppositeArcForm word b)
      (shorter : inner.between.length < form.between.length)
theorem exists_boundaryOccurrenceForm {n : ℕ}
    (word : SignedWord n) (a : Fin n)
    (hcount : (word.map edgeOfDart).count a = 1) :
    Nonempty (BoundaryOccurrenceForm word a) := by
  rcases exists_decomposition_of_count_eq_one word a hcount with
    ⟨negative, left, right, hword, hleft, hright⟩
  let remainder := right ++ left
  have hrotation :
      word.IsRotated (dart a negative :: remainder) := by
    rw [hword]
    simpa only [remainder, List.cons_append,
      List.append_assoc] using
      (List.isRotated_append
        (l := left) (l' := dart a negative :: right))
  exact ⟨
    { negative := negative
      remainder := remainder
      rotated := hrotation
      edge_not_mem_remainder := by
        simp only [remainder, List.map_append,
          List.mem_append, not_or]
        exact ⟨hright, hleft⟩ }⟩
private theorem OppositeArcForm.exists_handleStep_of_second_in_remainder {n : ℕ}
    {word : SignedWord n} {a : Fin n}
    (form : OppositeArcForm word a) {d : SignedDart (Fin n)}
    {tail : SignedWord n} (hbetween : form.between = d :: tail)
    (b : Fin n) (bNegative : Bool) (hd : d = dart b bNegative) (hba : b ≠ a)
    (hbTail : b ∉ tail.map edgeOfDart) (outsideNegative : Bool)
    (left right : SignedWord n)
    (hremainder : form.remainder = left ++ dart b outsideNegative :: right)
    (hopposite : outsideNegative = !bNegative)
    (hbLeft : b ∉ left.map edgeOfDart) (hbRight : b ∉ right.map edgeOfDart) :
    Nonempty (OppositeArcStep word form) := by
  cases horientation : form.firstNegative
  · let handleForm : InterleavedOccurrenceForm word a b :=
      { bNegativeInside := bNegative
        beforeB := []
        beforeNegA := tail
        beforeOutsideB := left
        remainder := right
        rotated := by
          have hrotated := form.rotated
          rw [hbetween, hd, hremainder, hopposite, horientation] at hrotated
          simpa [dart, List.cons_append, List.append_assoc] using hrotated
        edge_ne := hba.symm
        a_not_mem_beforeB := by simp
        a_not_mem_beforeNegA := by
          intro haTail
          apply form.edge_not_mem_between
          rw [hbetween]
          simp [haTail]
        a_not_mem_beforeOutsideB := by
          intro haLeft
          apply form.edge_not_mem_remainder
          rw [hremainder]
          simp [haLeft]
        a_not_mem_remainder := by
          intro haRight
          apply form.edge_not_mem_remainder
          rw [hremainder]
          simp [haRight]
        b_not_mem_beforeB := by simp
        b_not_mem_beforeNegA := hbTail
        b_not_mem_beforeOutsideB := hbLeft
        b_not_mem_remainder := hbRight }
    exact ⟨.actionable (.handle a b handleForm)⟩
  · let handleForm : InterleavedOccurrenceForm word a b :=
      { bNegativeInside := outsideNegative
        beforeB := left
        beforeNegA := right
        beforeOutsideB := []
        remainder := tail
        rotated := by
          have hrotate :=
            List.isRotated_append
              (l := dart a form.firstNegative :: dart b bNegative :: tail)
              (l' := dart a (!form.firstNegative) :: left ++ dart b outsideNegative :: right)
          have hrotated := form.rotated
          rw [hbetween, hd, hremainder] at hrotated
          apply hrotated.trans
          simpa [dart, horientation, hopposite, List.cons_append, List.append_assoc] using hrotate
        edge_ne := hba.symm
        a_not_mem_beforeB := by
          intro haLeft
          apply form.edge_not_mem_remainder
          rw [hremainder]
          simp [haLeft]
        a_not_mem_beforeNegA := by
          intro haRight
          apply form.edge_not_mem_remainder
          rw [hremainder]
          simp [haRight]
        a_not_mem_beforeOutsideB := by simp
        a_not_mem_remainder := by
          intro haTail
          apply form.edge_not_mem_between
          rw [hbetween]
          simp [haTail]
        b_not_mem_beforeB := hbLeft
        b_not_mem_beforeNegA := hbRight
        b_not_mem_beforeOutsideB := by simp
        b_not_mem_remainder := hbTail }
    exact ⟨.actionable (.handle a b handleForm)⟩
theorem OppositeArcForm.exists_step_of_usedMultiplicities {n : ℕ}
    {word : SignedWord n} {a : Fin n}
    (form : OppositeArcForm word a)
    (multiplicities : HasValidUsedMultiplicities word)
    (reduced : IsPairReduced word) :
    Nonempty (OppositeArcStep word form) := by
  classical
  cases hbetween : form.between with
  | nil =>
      exact (form.between_ne_nil reduced hbetween).elim
  | cons d tail =>
      let b : Fin n := edgeOfDart d
      let bNegative : Bool := dartNegative d
      have hd : d = dart b bNegative := by
        exact (dart_edgeOfDart_dartNegative d).symm
      have hbmem : b ∈ form.between.map edgeOfDart := by
        rw [hbetween]
        simp [b]
      have hbword : b ∈ word.map edgeOfDart := by
        apply (form.rotated.map edgeOfDart).mem_iff.mpr
        simp [hbetween, b]
      have hba : b ≠ a := by
        intro h
        exact form.edge_not_mem_between (h ▸ hbmem)
      have hab : a ≠ b := hba.symm
      let pattern :=
        Classical.choice
          (exists_edgePattern_of_multiplicity
            word b (multiplicities b hbword))
      cases pattern with
      | boundary hcount =>
          let boundaryForm :=
            Classical.choice
              (exists_boundaryOccurrenceForm word b hcount)
          exact ⟨.actionable (.boundary b boundaryForm)⟩
      | positiveCrosscap hpositive hnegative =>
          let crosscapForm :=
            Classical.choice
              (exists_positiveCrosscapOccurrenceForm
                word b hpositive hnegative)
          exact ⟨.actionable (.crosscap b crosscapForm)⟩
      | negativeCrosscap hpositive hnegative =>
          let crosscapForm :=
            Classical.choice
              (exists_negativeCrosscapOccurrenceForm
                word b hpositive hnegative)
          exact ⟨.actionable (.crosscap b crosscapForm)⟩
      | opposite hpositive hnegative =>
          have htotal :
              (word.map edgeOfDart).count b = 2 := by
            rw [count_edgeOfDart_eq_pos_add_neg,
              hpositive, hnegative]
          have hrotatedCount :=
            (form.rotated.map edgeOfDart).perm.count_eq b
          have hsum :
              (tail.map edgeOfDart).count b +
                  (form.remainder.map edgeOfDart).count b = 1 := by
            rw [htotal] at hrotatedCount
            simp only [hbetween, List.map_cons, List.map_append,
              List.count_cons, List.count_append] at hrotatedCount
            rw [hd, edgeOfDart_dart, edgeOfDart_dart] at hrotatedCount
            simp [hab] at hrotatedCount
            omega
          by_cases hbTail : b ∈ tail.map edgeOfDart
          · have htailPositive :
                0 < (tail.map edgeOfDart).count b :=
              List.count_pos_iff.mpr hbTail
            have htailCount :
                (tail.map edgeOfDart).count b = 1 := by
              omega
            have hremainderCount :
                (form.remainder.map edgeOfDart).count b = 0 := by
              omega
            have hbRemainder :
                b ∉ form.remainder.map edgeOfDart :=
              List.count_eq_zero.mp hremainderCount
            rcases exists_decomposition_of_count_eq_one
                tail b htailCount with
              ⟨secondNegative, left, right, htail,
                hbLeft, hbRight⟩
            have hpositiveCount :=
              form.rotated.perm.count_eq (.pos b)
            have hnegativeCount :=
              form.rotated.perm.count_eq (.neg b)
            rw [hpositive] at hpositiveCount
            rw [hnegative] at hnegativeCount
            have hopposite :
                secondNegative = !bNegative := by
              cases hfirst : bNegative <;>
                cases hsecond : secondNegative
              · simp only [Bool.not_false]
                exfalso
                cases haorientation : form.firstNegative <;>
                  simp [hbetween, hd, htail, dart, hfirst, hsecond,
                    haorientation, hab] at hpositiveCount
              · rfl
              · rfl
              · simp only [Bool.not_true]
                exfalso
                cases haorientation : form.firstNegative <;>
                  simp [hbetween, hd, htail, dart, hfirst, hsecond,
                    haorientation, hab] at hnegativeCount
            let innerRemainder :=
              right ++
                dart a (!form.firstNegative) ::
                  form.remainder ++ [dart a form.firstNegative]
            have hrotateInner :
                word.IsRotated
                  (dart b bNegative :: left ++
                    dart b (!bNegative) :: innerRemainder) := by
              have hmoveA :=
                List.isRotated_append
                  (l := [dart a form.firstNegative])
                  (l' := dart b bNegative :: left ++
                    dart b (!bNegative) ::
                      (right ++
                        dart a (!form.firstNegative) ::
                          form.remainder))
              apply form.rotated.trans
              rw [hbetween, hd, htail, hopposite]
              simpa only [innerRemainder, List.nil_append,
                List.cons_append, List.append_assoc] using hmoveA
            let inner : OppositeArcForm word b :=
              { firstNegative := bNegative
                between := left
                remainder := innerRemainder
                rotated := hrotateInner
                edge_not_mem_between := hbLeft
                edge_not_mem_remainder := by
                  simp [innerRemainder, hba, hbRight, hbRemainder] }
            have hlength := congrArg List.length htail
            have hshorter :
                inner.between.length < form.between.length := by
              simp only [inner, hbetween, List.length_cons]
              simp only [List.length_append, List.length_cons] at hlength
              omega
            exact ⟨.nested b inner hshorter⟩
          · have htailCount :
                (tail.map edgeOfDart).count b = 0 :=
              List.count_eq_zero.mpr hbTail
            have hremainderCount :
                (form.remainder.map edgeOfDart).count b = 1 := by
              omega
            rcases exists_decomposition_of_count_eq_one
                form.remainder b hremainderCount with
              ⟨outsideNegative, left, right, hremainder,
                hbLeft, hbRight⟩
            have hpositiveCount :=
              form.rotated.perm.count_eq (.pos b)
            have hnegativeCount :=
              form.rotated.perm.count_eq (.neg b)
            rw [hpositive] at hpositiveCount
            rw [hnegative] at hnegativeCount
            have hopposite :
                outsideNegative = !bNegative := by
              cases hfirst : bNegative <;>
                cases hsecond : outsideNegative
              · simp only [Bool.not_false]
                exfalso
                cases haorientation : form.firstNegative <;>
                  simp [hbetween, hd, hremainder, dart, hfirst, hsecond,
                    haorientation, hab] at hpositiveCount
              · rfl
              · rfl
              · simp only [Bool.not_true]
                exfalso
                cases haorientation : form.firstNegative <;>
                  simp [hbetween, hd, hremainder, dart, hfirst, hsecond,
                    haorientation, hab] at hnegativeCount
            exact form.exists_handleStep_of_second_in_remainder hbetween b bNegative hd hba
              hbTail outsideNegative left right hremainder hopposite hbLeft hbRight
noncomputable def OppositeArcForm.findActionableOfUsedMultiplicities {n : ℕ}
    {word : SignedWord n} {a : Fin n}
    (form : OppositeArcForm word a)
    (multiplicities : HasValidUsedMultiplicities word)
    (reduced : IsPairReduced word) :
    ActionablePairReductionFeature word := by
  let step :=
    Classical.choice
      (form.exists_step_of_usedMultiplicities
        multiplicities reduced)
  cases step with
  | actionable feature =>
      exact feature
  | nested b inner shorter =>
      exact inner.findActionableOfUsedMultiplicities
        multiplicities reduced
termination_by form.between.length
decreasing_by exact shorter
def InterleavedOccurrenceForm.displayedWord {n : ℕ}
    {word : SignedWord n} {a b : Fin n}
    (form : InterleavedOccurrenceForm word a b) :
    SignedWord n :=
  .pos a :: form.beforeB ++
    dart b form.bNegativeInside :: form.beforeNegA ++
    .neg a :: form.beforeOutsideB ++
    dart b (!form.bNegativeInside) :: form.remainder
def InterleavedOccurrenceForm.groupedWord {n : ℕ}
    {word : SignedWord n} {a b : Fin n}
    (form : InterleavedOccurrenceForm word a b) :
    SignedWord n :=
  [.pos a, .pos b, .neg a, .neg b] ++
    form.remainder ++ form.beforeOutsideB ++
    form.beforeNegA ++ form.beforeB
def InterleavedOccurrenceForm.negativeInsideSignedIso {n : ℕ}
    {word : SignedWord n} {a b : Fin n}
    (form : InterleavedOccurrenceForm word a b)
    (hnegative : form.bNegativeInside = true) :
    SignedPresentationIso
      (oneFace form.displayedWord)
      (Handle.source a b form.beforeB form.beforeNegA
        form.beforeOutsideB form.remainder) where
  edgeRelabeling := Dyck.reverseEdgeRelabeling b
  faceEquiv := Equiv.refl _
  boundary_rotated := by
    intro f
    rw [oneFace_boundary, oneFace_boundary]
    have hposA :
        (Dyck.reverseEdgeRelabeling b).mapDart (.pos a) = .pos a :=
      Dyck.reverseEdgeRelabeling_of_ne b a form.edge_ne false
    have hnegA :
        (Dyck.reverseEdgeRelabeling b).mapDart (.neg a) = .neg a :=
      Dyck.reverseEdgeRelabeling_of_ne b a form.edge_ne true
    simp only [InterleavedOccurrenceForm.displayedWord,
      List.map_cons, List.map_append, hposA, hnegA,
      hnegative, Bool.not_true, dart,
      Dyck.reverseEdgeRelabeling_neg,
      Dyck.reverseEdgeRelabeling_pos]
    rw [Dyck.reverseEdgeRelabeling_word b form.beforeB
        form.b_not_mem_beforeB,
      Dyck.reverseEdgeRelabeling_word b form.beforeNegA
        form.b_not_mem_beforeNegA,
      Dyck.reverseEdgeRelabeling_word b form.beforeOutsideB
        form.b_not_mem_beforeOutsideB,
      Dyck.reverseEdgeRelabeling_word b form.remainder
        form.b_not_mem_remainder]
    convert List.IsRotated.refl _ using 1
    all_goals
      simp only [List.nil_append, List.cons_append, List.append_assoc]
theorem InterleavedOccurrenceForm.exists_normalizationEquivalent_grouped {n : ℕ}
    {word : SignedWord n} {a b : Fin n}
    (form : InterleavedOccurrenceForm word a b)
    (valid : (oneFace word).IsSurfaceValid) :
    ∃ validGrouped : (oneFace form.groupedWord).IsSurfaceValid,
      NormalizationEquivalent
        ⟨oneFace word, valid⟩
        ⟨oneFace form.groupedWord, validGrouped⟩ := by
  let sourceRotation :=
    oneFaceSignedIsoOfIsRotated form.rotated
  let validDisplayed :
      (oneFace form.displayedWord).IsSurfaceValid :=
    sourceRotation.isSurfaceValid valid
  have hToDisplayed :
      NormalizationEquivalent
        ⟨oneFace word, valid⟩
        ⟨oneFace form.displayedWord, validDisplayed⟩ :=
    NormalizationEquivalent.ofSignedIso sourceRotation
  cases horientation : form.bNegativeInside
  · have hsource :
        oneFace form.displayedWord =
          Handle.source a b form.beforeB form.beforeNegA
            form.beforeOutsideB form.remainder := by
      simp [InterleavedOccurrenceForm.displayedWord,
        Handle.source, Dyck.source, dart, horientation,
        List.cons_append, List.append_assoc]
    let validSource :
        (Handle.source a b form.beforeB form.beforeNegA
          form.beforeOutsideB form.remainder).IsSurfaceValid :=
      hsource ▸ validDisplayed
    let validTarget :
        (Handle.target a b form.beforeB form.beforeNegA
          form.beforeOutsideB form.remainder).IsSurfaceValid :=
      Handle.target_isSurfaceValid a b form.beforeB form.beforeNegA
        form.beforeOutsideB form.remainder validSource
    have hHandle :
        NormalizationEquivalent
          ⟨Handle.source a b form.beforeB form.beforeNegA
            form.beforeOutsideB form.remainder, validSource⟩
          ⟨Handle.target a b form.beforeB form.beforeNegA
            form.beforeOutsideB form.remainder, validTarget⟩ :=
      Handle.normalizationEquivalent a b
        form.beforeB form.beforeNegA
        form.beforeOutsideB form.remainder
        form.edge_ne
        form.a_not_mem_beforeB form.a_not_mem_beforeNegA
        form.a_not_mem_beforeOutsideB form.a_not_mem_remainder
        form.b_not_mem_beforeB form.b_not_mem_beforeNegA
        form.b_not_mem_beforeOutsideB form.b_not_mem_remainder
        validSource validTarget
    let targetRotation :=
      oneFaceSignedIsoOfIsRotated
        (Handle.target_boundary_isRotated_handle a b
          form.beforeB form.beforeNegA
          form.beforeOutsideB form.remainder)
    let validGrouped :
        (oneFace form.groupedWord).IsSurfaceValid :=
      targetRotation.isSurfaceValid validTarget
    have hDisplayed :
        (⟨oneFace form.displayedWord, validDisplayed⟩ :
          ValidPresentation) =
          ⟨Handle.source a b form.beforeB form.beforeNegA
            form.beforeOutsideB form.remainder, validSource⟩ :=
      ValidPresentation.ext hsource
    rw [hDisplayed] at hToDisplayed
    exact ⟨validGrouped,
      hToDisplayed.trans
        (hHandle.trans
          (NormalizationEquivalent.ofSignedIso targetRotation))⟩
  · let signIso := form.negativeInsideSignedIso horientation
    let validSource :
        (Handle.source a b form.beforeB form.beforeNegA
          form.beforeOutsideB form.remainder).IsSurfaceValid :=
      signIso.isSurfaceValid validDisplayed
    let validTarget :
        (Handle.target a b form.beforeB form.beforeNegA
          form.beforeOutsideB form.remainder).IsSurfaceValid :=
      Handle.target_isSurfaceValid a b form.beforeB form.beforeNegA
        form.beforeOutsideB form.remainder validSource
    have hHandle :
        NormalizationEquivalent
          ⟨Handle.source a b form.beforeB form.beforeNegA
            form.beforeOutsideB form.remainder, validSource⟩
          ⟨Handle.target a b form.beforeB form.beforeNegA
            form.beforeOutsideB form.remainder, validTarget⟩ :=
      Handle.normalizationEquivalent a b
        form.beforeB form.beforeNegA
        form.beforeOutsideB form.remainder
        form.edge_ne
        form.a_not_mem_beforeB form.a_not_mem_beforeNegA
        form.a_not_mem_beforeOutsideB form.a_not_mem_remainder
        form.b_not_mem_beforeB form.b_not_mem_beforeNegA
        form.b_not_mem_beforeOutsideB form.b_not_mem_remainder
        validSource validTarget
    let targetRotation :=
      oneFaceSignedIsoOfIsRotated
        (Handle.target_boundary_isRotated_handle a b
          form.beforeB form.beforeNegA
          form.beforeOutsideB form.remainder)
    let validGrouped :
        (oneFace form.groupedWord).IsSurfaceValid :=
      targetRotation.isSurfaceValid validTarget
    exact ⟨validGrouped,
      hToDisplayed.trans
        ((NormalizationEquivalent.ofSignedIso signIso).trans
          (hHandle.trans
            (NormalizationEquivalent.ofSignedIso targetRotation)))⟩
def BoundaryOccurrenceForm.headWord {n : ℕ}
    {word : SignedWord n} {a : Fin n}
    (form : BoundaryOccurrenceForm word a) :
    SignedWord n :=
  dart a form.negative :: form.remainder
theorem BoundaryOccurrenceForm.exists_normalizationEquivalent_head {n : ℕ}
    {word : SignedWord n} {a : Fin n}
    (form : BoundaryOccurrenceForm word a)
    (valid : (oneFace word).IsSurfaceValid) :
    ∃ validHead : (oneFace form.headWord).IsSurfaceValid,
      NormalizationEquivalent
        ⟨oneFace word, valid⟩
        ⟨oneFace form.headWord, validHead⟩ := by
  let rotation :=
    oneFaceSignedIsoOfIsRotated form.rotated
  let validHead :
      (oneFace form.headWord).IsSurfaceValid :=
    rotation.isSurfaceValid valid
  exact ⟨validHead, NormalizationEquivalent.ofSignedIso rotation⟩
def CrosscapOccurrenceForm.groupedWord {n : ℕ}
    {word : SignedWord n} {a : Fin n}
    (form : CrosscapOccurrenceForm word a) :
    SignedWord n :=
  [dart a form.negative, dart a form.negative] ++
    inverseWord form.remainder ++ form.between
theorem CrosscapOccurrenceForm.positiveTarget_isRotated_grouped {n : ℕ}
    {word : SignedWord n} {a : Fin n}
    (form : CrosscapOccurrenceForm word a)
    (hpositive : form.negative = false) :
    (Crosscap.target a form.between form.remainder).boundary 0 |>.IsRotated
      form.groupedWord := by
  simp only [Crosscap.target, oneFace_boundary_zero]
  convert
    (List.isRotated_append
      (l := form.between)
      (l' := [SignedDart.pos a, SignedDart.pos a] ++
        inverseWord form.remainder)) using 1
  all_goals
    simp [CrosscapOccurrenceForm.groupedWord, dart, hpositive,
      List.cons_append, List.append_assoc]
theorem CrosscapOccurrenceForm.negativeTarget_isRotated_grouped {n : ℕ}
    {word : SignedWord n} {a : Fin n}
    (form : CrosscapOccurrenceForm word a)
    (hnegative : form.negative = true) :
    (Crosscap.negativeTarget a form.between form.remainder).boundary 0 |>.IsRotated
      form.groupedWord := by
  simp only [Crosscap.negativeTarget, oneFace_boundary_zero]
  convert
    (List.isRotated_append
      (l := form.between)
      (l' := [SignedDart.neg a, SignedDart.neg a] ++
        inverseWord form.remainder)) using 1
  all_goals
    simp [CrosscapOccurrenceForm.groupedWord, dart, hnegative,
      List.cons_append, List.append_assoc]
theorem CrosscapOccurrenceForm.exists_normalizationEquivalent_grouped {n : ℕ}
    {word : SignedWord n} {a : Fin n}
    (form : CrosscapOccurrenceForm word a)
    (valid : (oneFace word).IsSurfaceValid) :
    ∃ validGrouped : (oneFace form.groupedWord).IsSurfaceValid,
      NormalizationEquivalent
        ⟨oneFace word, valid⟩
        ⟨oneFace form.groupedWord, validGrouped⟩ := by
  let sourceRotation :=
    oneFaceSignedIsoOfIsRotated form.rotated
  have hToDisplayed :
      NormalizationEquivalent
        ⟨oneFace word, valid⟩
        ⟨oneFace
            (dart a form.negative :: form.between ++
              dart a form.negative :: form.remainder),
          sourceRotation.isSurfaceValid valid⟩ :=
    NormalizationEquivalent.ofSignedIso sourceRotation
  cases horientation : form.negative
  · have hsource :
        oneFace
            (dart a form.negative :: form.between ++
              dart a form.negative :: form.remainder) =
          Crosscap.source a form.between form.remainder := by
      simp [Crosscap.source, dart, horientation,
        List.cons_append]
    let validSource :
        (Crosscap.source a form.between form.remainder).IsSurfaceValid :=
      hsource ▸ sourceRotation.isSurfaceValid valid
    let validTarget :
        (Crosscap.target a form.between form.remainder).IsSurfaceValid :=
      Crosscap.target_isSurfaceValid a form.between form.remainder validSource
    have hCrosscap :
        NormalizationEquivalent
          ⟨Crosscap.source a form.between form.remainder, validSource⟩
          ⟨Crosscap.target a form.between form.remainder, validTarget⟩ :=
      Crosscap.normalizationEquivalent a form.between form.remainder
        form.edge_not_mem_between form.edge_not_mem_remainder
        validSource validTarget
    let targetRotation :=
      oneFaceSignedIsoOfIsRotated
        (form.positiveTarget_isRotated_grouped horientation)
    let validGrouped :
        (oneFace form.groupedWord).IsSurfaceValid :=
      targetRotation.isSurfaceValid validTarget
    have hDisplayed :
        (⟨oneFace
              (dart a form.negative :: form.between ++
                dart a form.negative :: form.remainder),
            sourceRotation.isSurfaceValid valid⟩ :
          ValidPresentation) =
          ⟨Crosscap.source a form.between form.remainder, validSource⟩ :=
      ValidPresentation.ext hsource
    rw [hDisplayed] at hToDisplayed
    exact ⟨validGrouped,
      hToDisplayed.trans
        (hCrosscap.trans
          (NormalizationEquivalent.ofSignedIso targetRotation))⟩
  · have hsource :
        oneFace
            (dart a form.negative :: form.between ++
              dart a form.negative :: form.remainder) =
          Crosscap.negativeSource a form.between form.remainder := by
      simp [Crosscap.negativeSource, dart, horientation,
        List.cons_append]
    let validSource :
        (Crosscap.negativeSource a form.between form.remainder).IsSurfaceValid :=
      hsource ▸ sourceRotation.isSurfaceValid valid
    let validTarget :
        (Crosscap.negativeTarget a form.between form.remainder).IsSurfaceValid :=
      Crosscap.negativeTarget_isSurfaceValid
        a form.between form.remainder validSource
    have hCrosscap :
        NormalizationEquivalent
          ⟨Crosscap.negativeSource a form.between form.remainder, validSource⟩
          ⟨Crosscap.negativeTarget a form.between form.remainder, validTarget⟩ :=
      Crosscap.negativeNormalizationEquivalent
        a form.between form.remainder
        form.edge_not_mem_between form.edge_not_mem_remainder
        validSource validTarget
    let targetRotation :=
      oneFaceSignedIsoOfIsRotated
        (form.negativeTarget_isRotated_grouped horientation)
    let validGrouped :
        (oneFace form.groupedWord).IsSurfaceValid :=
      targetRotation.isSurfaceValid validTarget
    have hDisplayed :
        (⟨oneFace
              (dart a form.negative :: form.between ++
                dart a form.negative :: form.remainder),
            sourceRotation.isSurfaceValid valid⟩ :
          ValidPresentation) =
          ⟨Crosscap.negativeSource a form.between form.remainder,
            validSource⟩ :=
      ValidPresentation.ext hsource
    rw [hDisplayed] at hToDisplayed
    exact ⟨validGrouped,
      hToDisplayed.trans
        (hCrosscap.trans
          (NormalizationEquivalent.ofSignedIso targetRotation))⟩
theorem ActionablePairReductionFeature.block_word_append_residualWord {n : ℕ}
    {word : SignedWord n}
    (feature : ActionablePairReductionFeature word) :
    feature.block.word ++ feature.residualWord =
      match feature with
      | .boundary _ form => form.headWord
      | .crosscap _ form => form.groupedWord
      | .handle _ _ form => form.groupedWord := by
  cases feature <;>
    simp [ActionablePairReductionFeature.block,
      ExtractedBlock.word,
      ActionablePairReductionFeature.residualWord,
      BoundaryOccurrenceForm.headWord,
      CrosscapOccurrenceForm.groupedWord,
      InterleavedOccurrenceForm.groupedWord,
      List.append_assoc]
inductive ActionablePairReductionResult {n : ℕ}
    (word : SignedWord n)
    (valid : (oneFace word).IsSurfaceValid)
  | boundary (a : Fin n) (form : BoundaryOccurrenceForm word a)
      (validHead : (oneFace form.headWord).IsSurfaceValid)
      (equivalent :
        NormalizationEquivalent
          ⟨oneFace word, valid⟩
          ⟨oneFace form.headWord, validHead⟩)
  | crosscap (a : Fin n) (form : CrosscapOccurrenceForm word a)
      (validGrouped : (oneFace form.groupedWord).IsSurfaceValid)
      (equivalent :
        NormalizationEquivalent
          ⟨oneFace word, valid⟩
          ⟨oneFace form.groupedWord, validGrouped⟩)
  | handle (a b : Fin n) (form : InterleavedOccurrenceForm word a b)
      (validGrouped : (oneFace form.groupedWord).IsSurfaceValid)
      (equivalent :
        NormalizationEquivalent
          ⟨oneFace word, valid⟩
          ⟨oneFace form.groupedWord, validGrouped⟩)
namespace ActionablePairReductionResult
def feature {n : ℕ} {word : SignedWord n}
    {valid : (oneFace word).IsSurfaceValid} :
    ActionablePairReductionResult word valid →
      ActionablePairReductionFeature word
  | .boundary a form _ _ => .boundary a form
  | .crosscap a form _ _ => .crosscap a form
  | .handle a b form _ _ => .handle a b form
def targetWord {n : ℕ} {word : SignedWord n}
    {valid : (oneFace word).IsSurfaceValid}
    (result : ActionablePairReductionResult word valid) :
    SignedWord n :=
  result.feature.block.word ++ result.feature.residualWord
def target {n : ℕ} {word : SignedWord n}
    {valid : (oneFace word).IsSurfaceValid} :
    ActionablePairReductionResult word valid → ValidPresentation
  | .boundary _ form validHead _ =>
      ⟨oneFace form.headWord, validHead⟩
  | .crosscap _ form validGrouped _ =>
      ⟨oneFace form.groupedWord, validGrouped⟩
  | .handle _ _ form validGrouped _ =>
      ⟨oneFace form.groupedWord, validGrouped⟩
theorem target_presentation_eq_oneFace_targetWord {n : ℕ}
    {word : SignedWord n}
    {valid : (oneFace word).IsSurfaceValid}
    (result : ActionablePairReductionResult word valid) :
    result.target.presentation = oneFace result.targetWord := by
  cases result <;>
    simp [target, targetWord, feature,
      ActionablePairReductionFeature.block_word_append_residualWord]
theorem targetWordValid {n : ℕ}
    {word : SignedWord n}
    {valid : (oneFace word).IsSurfaceValid}
    (result : ActionablePairReductionResult word valid) :
    (oneFace result.targetWord).IsSurfaceValid :=
  result.target_presentation_eq_oneFace_targetWord ▸ result.target.valid
theorem equivalent {n : ℕ} {word : SignedWord n}
    {valid : (oneFace word).IsSurfaceValid}
    (result : ActionablePairReductionResult word valid) :
    NormalizationEquivalent
      ⟨oneFace word, valid⟩ result.target := by
  cases result with
  | boundary _ _ _ equivalent => exact equivalent
  | crosscap _ _ _ equivalent => exact equivalent
  | handle _ _ _ _ equivalent => exact equivalent
theorem equivalent_to_targetWord {n : ℕ}
    {word : SignedWord n}
    {valid : (oneFace word).IsSurfaceValid}
    (result : ActionablePairReductionResult word valid) :
    NormalizationEquivalent
      ⟨oneFace word, valid⟩
      ⟨oneFace result.targetWord, result.targetWordValid⟩ := by
  have hnode :
      result.target =
        ⟨oneFace result.targetWord,
          result.targetWordValid⟩ := by
    apply ValidPresentation.ext
    exact result.target_presentation_eq_oneFace_targetWord
  rw [← hnode]
  exact result.equivalent
end ActionablePairReductionResult
noncomputable def ActionablePairReductionFeature.extract {n : ℕ}
    {word : SignedWord n}
    (feature : ActionablePairReductionFeature word)
    (valid : (oneFace word).IsSurfaceValid) :
    ActionablePairReductionResult word valid := by
  cases feature with
  | boundary a form =>
      let witness :=
        form.exists_normalizationEquivalent_head valid
      let validHead := Classical.choose witness
      let equivalent := Classical.choose_spec witness
      exact .boundary a form validHead equivalent
  | crosscap a form =>
      let witness :=
        form.exists_normalizationEquivalent_grouped valid
      let validGrouped := Classical.choose witness
      let equivalent := Classical.choose_spec witness
      exact .crosscap a form validGrouped equivalent
  | handle a b form =>
      let witness :=
        form.exists_normalizationEquivalent_grouped valid
      let validGrouped := Classical.choose witness
      let equivalent := Classical.choose_spec witness
      exact .handle a b form validGrouped equivalent
@[simp]
theorem ActionablePairReductionFeature.feature_extract {n : ℕ}
    {word : SignedWord n}
    (feature : ActionablePairReductionFeature word)
    (valid : (oneFace word).IsSurfaceValid) :
    (feature.extract valid).feature = feature := by
  cases feature <;>
    simp [ActionablePairReductionFeature.extract,
      ActionablePairReductionResult.feature]
@[simp]
theorem ActionablePairReductionFeature.targetWord_extract {n : ℕ}
    {word : SignedWord n}
    (feature : ActionablePairReductionFeature word)
    (valid : (oneFace word).IsSurfaceValid) :
    (feature.extract valid).targetWord =
      feature.block.word ++ feature.residualWord := by
  simp [ActionablePairReductionResult.targetWord]
structure MarkedActionablePairReductionResult {n : ℕ}
    {tokens : MarkedWord n}
    (marked : MarkedActionablePairReductionFeature tokens)
    (valid :
      (oneFace (expand tokens)).IsSurfaceValid) :
    Prop where
  targetValid :
    (oneFace
      (expand marked.targetTokens)).IsSurfaceValid
  targetSeparated :
    IsSeparated marked.targetTokens
  targetClassified :
    AllClassified marked.targetTokens
  targetProtectedNodup :
    (protectedNames
      marked.targetTokens).Nodup
  equivalent :
    NormalizationEquivalent
      ⟨oneFace (expand tokens), valid⟩
      ⟨oneFace
        (expand marked.targetTokens),
        targetValid⟩
namespace MarkedActionablePairReductionFeature
theorem extract {n : ℕ}
    {tokens : MarkedWord n}
    (marked : MarkedActionablePairReductionFeature tokens)
    (separated : IsSeparated tokens)
    (classified : AllClassified tokens)
    (protectedNodup :
      (protectedNames tokens).Nodup)
    (valid :
      (oneFace (expand tokens)).IsSurfaceValid) :
    MarkedActionablePairReductionResult marked valid := by
  let result :=
    (marked.expandedFeature separated).extract valid
  have htarget :
      result.targetWord =
        expand marked.targetTokens := by
    rw [ActionablePairReductionFeature.targetWord_extract]
    exact
      marked.expandedFeature_block_word_append_residualWord
        separated
  have targetValid :
      (oneFace
        (expand marked.targetTokens)).IsSurfaceValid := by
    rw [← htarget]
    exact result.targetWordValid
  refine
    { targetValid := targetValid
      targetSeparated :=
        marked.targetTokens_isSeparated separated
      targetClassified :=
        marked.targetTokens_allClassified classified
      targetProtectedNodup :=
        marked.targetTokens_protectedNames_nodup
          separated protectedNodup
      equivalent := ?_ }
  have hequivalent := result.equivalent_to_targetWord
  simpa only [htarget] using hequivalent
end MarkedActionablePairReductionFeature
namespace MarkedCancellablePair
noncomputable def cancellationTargetTokens {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedCancellablePair tokens)
    (valid :
      (oneFace
        (expand tokens)).IsSurfaceValid) :
    MarkedWord n :=
  lowerTokensAvoiding pair.edge
    pair.tailTokens (pair.edge_not_mem_tailTokens valid)
end MarkedCancellablePair
structure MarkedCancellationResult {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedCancellablePair tokens)
    (valid :
      (oneFace (expand tokens)).IsSurfaceValid) :
    Prop where
  targetValid :
    (oneFace
      (expand
        (pair.cancellationTargetTokens valid))).IsSurfaceValid
  targetSeparated :
    IsSeparated
      (pair.cancellationTargetTokens valid)
  targetClassified :
    AllClassified
      (pair.cancellationTargetTokens valid)
  targetProtectedNodup :
    (protectedNames
      (pair.cancellationTargetTokens valid)).Nodup
  equivalent :
    NormalizationEquivalent
      ⟨oneFace (expand tokens), valid⟩
      ⟨oneFace
        (expand
          (pair.cancellationTargetTokens valid)),
        targetValid⟩
namespace MarkedCancellablePair
theorem cancel {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedCancellablePair tokens)
    (separated : IsSeparated tokens)
    (classified : AllClassified tokens)
    (protectedNodup :
      (protectedNames tokens).Nodup)
    (valid :
      (oneFace (expand tokens)).IsSurfaceValid)
    (tail_nonempty :
      expand pair.tailTokens ≠ []) :
    MarkedCancellationResult pair valid := by
  let ha := pair.edge_not_mem_tailTokens valid
  let targetTokens := pair.cancellationTargetTokens valid
  have tailClassified :
      AllClassified pair.tailTokens := by
    have displayed :=
      classified.of_isRotated pair.rotated
    intro token htoken
    exact displayed token (by simp [htoken])
  have targetClassified :
      AllClassified targetTokens :=
    by
      dsimp [targetTokens,
        MarkedCancellablePair.cancellationTargetTokens]
      exact
        tailClassified.lowerTokensAvoiding
          pair.edge pair.tailTokens ha
  have targetSeparated :
      IsSeparated targetTokens :=
    by
      dsimp [targetTokens,
        MarkedCancellablePair.cancellationTargetTokens]
      exact
        (pair.tailTokens_isSeparated separated).lowerTokensAvoiding
          pair.edge pair.tailTokens ha
  have targetProtectedNodup :
      (protectedNames targetTokens).Nodup :=
    by
      dsimp [targetTokens,
        MarkedCancellablePair.cancellationTargetTokens]
      exact
        protectedNames_nodup_lowerTokensAvoiding
          pair.edge pair.tailTokens ha
          (pair.tailTokens_protectedNames_nodup protectedNodup)
  have htarget :
      expand targetTokens =
        Cancellation.lowerTail pair.edge
          (expand pair.tailTokens) := by
    exact expand_lowerTokensAvoiding
      pair.edge pair.tailTokens ha
  have hlower :
      Cancellation.lowerTail pair.edge
          (expand pair.tailTokens) ≠ [] :=
    Cancellation.lowerTail_ne_nil_of_ne_nil
      pair.edge (expand pair.tailTokens)
      ha tail_nonempty
  cases hnegative : pair.negativeFirst
  · have hrotated :
        (expand tokens).IsRotated
          ([.pos pair.edge, .neg pair.edge] ++
            expand pair.tailTokens) := by
      have hexpanded :=
        expand_isRotated pair.rotated
      simpa [dart, hnegative] using hexpanded
    let validTarget :
        (Cancellation.target
          (Cancellation.lowerTail pair.edge
            (expand
              pair.tailTokens))).IsSurfaceValid :=
      Cancellation.target_isSurfaceValid
        (Cancellation.lowerTail pair.edge
          (expand pair.tailTokens))
        hlower
        ((Cancellation.namedSourceSignedIso pair.edge
          (expand pair.tailTokens) ha).isSurfaceValid
          ((oneFaceSignedIsoOfIsRotated
            hrotated).isSurfaceValid valid))
    have targetValid :
        (oneFace
          (expand targetTokens)).IsSurfaceValid := by
      rw [htarget]
      exact validTarget
    refine
      { targetValid := by
          simpa [targetTokens] using targetValid
        targetSeparated := targetSeparated
        targetClassified := targetClassified
        targetProtectedNodup := targetProtectedNodup
        equivalent := ?_ }
    have hequivalent :=
      Cancellation.normalizationEquivalentOfIsRotated
        (expand tokens) pair.edge
        (expand pair.tailTokens)
        hrotated ha hlower valid
    have htargetTokens :
        pair.cancellationTargetTokens valid =
          targetTokens := rfl
    simpa only [htargetTokens, htarget] using hequivalent
  · have hrotated :
        (expand tokens).IsRotated
          ([.neg pair.edge, .pos pair.edge] ++
            expand pair.tailTokens) := by
      have hexpanded :=
        expand_isRotated pair.rotated
      simpa [dart, hnegative] using hexpanded
    let validTarget :
        (Cancellation.target
          (Cancellation.lowerTail pair.edge
            (expand
              pair.tailTokens))).IsSurfaceValid :=
      Cancellation.target_isSurfaceValid
        (Cancellation.lowerTail pair.edge
          (expand pair.tailTokens))
        hlower
        ((Cancellation.namedSourceSignedIso pair.edge
          (expand pair.tailTokens) ha).isSurfaceValid
          ((Cancellation.negativeNamedSourceSignedIso
            pair.edge
            (expand pair.tailTokens) ha).isSurfaceValid
            ((oneFaceSignedIsoOfIsRotated
              hrotated).isSurfaceValid valid)))
    have targetValid :
        (oneFace
          (expand targetTokens)).IsSurfaceValid := by
      rw [htarget]
      exact validTarget
    refine
      { targetValid := by
          simpa [targetTokens] using targetValid
        targetSeparated := targetSeparated
        targetClassified := targetClassified
        targetProtectedNodup := targetProtectedNodup
        equivalent := ?_ }
    have hequivalent :=
      Cancellation.negativeNormalizationEquivalentOfIsRotated
        (expand tokens) pair.edge
        (expand pair.tailTokens)
        hrotated ha hlower valid
    have htargetTokens :
        pair.cancellationTargetTokens valid =
          targetTokens := rfl
    simpa only [htargetTokens, htarget] using hequivalent
end MarkedCancellablePair
structure MarkedBoundaryClosureResult {n : ℕ}
    {tokens : MarkedWord n}
    (closure : MarkedBoundaryClosure tokens)
    (valid :
      (oneFace (expand tokens)).IsSurfaceValid) :
    Prop where
  targetValid :
    (oneFace
      (expand closure.targetTokens)).IsSurfaceValid
  targetSeparated :
    IsSeparated closure.targetTokens
  targetClassified :
    AllClassified closure.targetTokens
  targetProtectedNodup :
    (protectedNames
      closure.targetTokens).Nodup
  equivalent :
    NormalizationEquivalent
      ⟨oneFace (expand tokens), valid⟩
      ⟨oneFace
        (expand closure.targetTokens),
        targetValid⟩
namespace MarkedBoundaryClosure
theorem close {n : ℕ}
    {tokens : MarkedWord n}
    (closure : MarkedBoundaryClosure tokens)
    (separated : IsSeparated tokens)
    (classified : AllClassified tokens)
    (protectedNodup :
      (protectedNames tokens).Nodup)
    (valid :
      (oneFace (expand tokens)).IsSurfaceValid) :
    MarkedBoundaryClosureResult closure valid := by
  let rotation :=
    oneFaceSignedIsoOfIsRotated
      closure.expand_isRotated_target
  let targetValid :
      (oneFace
        (expand
          closure.targetTokens)).IsSurfaceValid :=
    rotation.isSurfaceValid valid
  exact
    { targetValid := targetValid
      targetSeparated :=
        closure.targetTokens_isSeparated separated valid
      targetClassified :=
        closure.targetTokens_allClassified classified
      targetProtectedNodup :=
        closure.targetTokens_protectedNames_nodup
          separated valid protectedNodup
      equivalent :=
        NormalizationEquivalent.ofSignedIso rotation }
end MarkedBoundaryClosure
structure MarkedBoundaryAtomRotateResult {n : ℕ}
    {tokens : MarkedWord n}
    (step : MarkedBoundaryAtomRotate tokens)
    (valid :
      (oneFace
        (expand tokens)).IsSurfaceValid) :
    Prop where
  targetValid :
    (oneFace
      (expand step.targetTokens)).IsSurfaceValid
  targetSeparated :
    IsSeparated step.targetTokens
  targetClassified :
    AllClassified step.targetTokens
  targetProtectedNodup :
    (protectedNames
      step.targetTokens).Nodup
  equivalent :
    NormalizationEquivalent
      ⟨oneFace (expand tokens), valid⟩
      ⟨oneFace
        (expand step.targetTokens),
        targetValid⟩
namespace MarkedBoundaryAtomRotate
theorem rotate {n : ℕ}
    {tokens : MarkedWord n}
    (step : MarkedBoundaryAtomRotate tokens)
    (separated : IsSeparated tokens)
    (classified : AllClassified tokens)
    (protectedNodup :
      (protectedNames tokens).Nodup)
    (valid :
      (oneFace
        (expand tokens)).IsSurfaceValid) :
    MarkedBoundaryAtomRotateResult step valid := by
  let sourceRotation :=
    oneFaceSignedIsoOfIsRotated
      step.expand_isRotated_sourceWord
  let validSourceWord :
      (oneFace
        (BoundaryAtomRotate.sourceWord
          step.carrier step.hole step.carrierNegative
          step.holeNegative
          (expand step.insideTokens)
          (expand
            step.outsideTokens))).IsSurfaceValid :=
    sourceRotation.isSurfaceValid valid
  let witness :=
    BoundaryAtomRotate.exists_normalizationEquivalent
      step.carrier step.hole step.carrierNegative
      step.holeNegative
      (expand step.insideTokens)
      (expand step.outsideTokens)
      step.carrier_ne_hole
      step.carrier_not_mem_inside
      step.carrier_not_mem_outside
      validSourceWord
  let validTargetWord := Classical.choose witness
  have hequivalentWord := Classical.choose_spec witness
  have htarget :
      expand step.targetTokens =
        BoundaryAtomRotate.targetWord
          step.carrier step.hole step.carrierNegative
          step.holeNegative
          (expand step.insideTokens)
          (expand step.outsideTokens) :=
    step.expand_targetTokens
  have targetValid :
      (oneFace
        (expand
          step.targetTokens)).IsSurfaceValid := by
    rw [htarget]
    exact validTargetWord
  refine
    { targetValid := targetValid
      targetSeparated :=
        step.targetTokens_isSeparated separated
      targetClassified :=
        step.targetTokens_allClassified classified
      targetProtectedNodup :=
        step.targetTokens_protectedNames_nodup
          protectedNodup
      equivalent := ?_ }
  have hrotation :
      NormalizationEquivalent
        ⟨oneFace
          (expand tokens), valid⟩
        ⟨oneFace
          (BoundaryAtomRotate.sourceWord
            step.carrier step.hole step.carrierNegative
            step.holeNegative
            (expand step.insideTokens)
            (expand step.outsideTokens)),
          validSourceWord⟩ :=
    NormalizationEquivalent.ofSignedIso sourceRotation
  have hchain := hrotation.trans hequivalentWord
  simpa only [htarget] using hchain
end MarkedBoundaryAtomRotate
structure MarkedBoundaryBlockCommuteResult {n : ℕ}
    {tokens : MarkedWord n}
    (commute : MarkedBoundaryBlockCommute tokens)
    (valid :
      (oneFace
        (expand tokens)).IsSurfaceValid) :
    Prop where
  targetValid :
    (oneFace
      (expand commute.targetTokens)).IsSurfaceValid
  targetSeparated :
    IsSeparated commute.targetTokens
  targetClassified :
    AllClassified commute.targetTokens
  targetProtectedNodup :
    (protectedNames
      commute.targetTokens).Nodup
  equivalent :
    NormalizationEquivalent
      ⟨oneFace (expand tokens), valid⟩
      ⟨oneFace
        (expand commute.targetTokens),
        targetValid⟩
namespace MarkedBoundaryBlockCommute
theorem commute {n : ℕ}
    {tokens : MarkedWord n}
    (step : MarkedBoundaryBlockCommute tokens)
    (separated : IsSeparated tokens)
    (classified : AllClassified tokens)
    (protectedNodup :
      (protectedNames tokens).Nodup)
    (valid :
      (oneFace
        (expand tokens)).IsSurfaceValid) :
    MarkedBoundaryBlockCommuteResult step valid := by
  cases hnegative : step.carrierNegative
  · have hsource :
        (expand tokens).IsRotated
          (BoundaryBlockCommute.sourceWord
            step.outer step.carrier step.hole
            step.outerNegative step.holeNegative
            (expand step.insideTokens)
            (expand step.outsideTokens)) := by
      simpa [hnegative] using step.expand_isRotated_sourceWord
    let sourceRotation :=
      oneFaceSignedIsoOfIsRotated hsource
    let validSourceWord :
        (oneFace
          (BoundaryBlockCommute.sourceWord
            step.outer step.carrier step.hole
            step.outerNegative step.holeNegative
            (expand step.insideTokens)
            (expand
              step.outsideTokens))).IsSurfaceValid :=
      sourceRotation.isSurfaceValid valid
    let witness :=
      BoundaryBlockCommute.exists_positiveNormalizationEquivalent
        step.outer step.carrier step.hole
        step.outerNegative step.holeNegative
        (expand step.insideTokens)
        (expand step.outsideTokens)
        step.carrier_ne_hole step.carrier_ne_outer
        step.carrier_not_mem_inside
        step.carrier_not_mem_outside validSourceWord
    let validTargetWord := Classical.choose witness
    have hequivalentWord := Classical.choose_spec witness
    have htarget :
        expand step.targetTokens =
          BoundaryBlockCommute.targetWord
            step.outer step.carrier step.hole
            step.outerNegative step.holeNegative
            (expand step.insideTokens)
            (expand step.outsideTokens) := by
      simpa [hnegative] using step.expand_targetTokens
    have targetValid :
        (oneFace
          (expand
            step.targetTokens)).IsSurfaceValid := by
      rw [htarget]
      exact validTargetWord
    refine
      { targetValid := targetValid
        targetSeparated :=
          step.targetTokens_isSeparated separated
        targetClassified :=
          step.targetTokens_allClassified classified
        targetProtectedNodup :=
          step.targetTokens_protectedNames_nodup
            protectedNodup
        equivalent := ?_ }
    have hrotation :
        NormalizationEquivalent
          ⟨oneFace
            (expand tokens), valid⟩
          ⟨oneFace
            (BoundaryBlockCommute.sourceWord
              step.outer step.carrier step.hole
              step.outerNegative step.holeNegative
              (expand step.insideTokens)
              (expand step.outsideTokens)),
            validSourceWord⟩ :=
      NormalizationEquivalent.ofSignedIso sourceRotation
    have hchain := hrotation.trans hequivalentWord
    simpa only [htarget] using hchain
  · have hsource :
        (expand tokens).IsRotated
          (BoundaryBlockCommute.negativeSourceWord
            step.outer step.carrier step.hole
            step.outerNegative step.holeNegative
            (expand step.insideTokens)
            (expand step.outsideTokens)) := by
      simpa [hnegative] using step.expand_isRotated_sourceWord
    let sourceRotation :=
      oneFaceSignedIsoOfIsRotated hsource
    let validSourceWord :
        (oneFace
          (BoundaryBlockCommute.negativeSourceWord
            step.outer step.carrier step.hole
            step.outerNegative step.holeNegative
            (expand step.insideTokens)
            (expand
              step.outsideTokens))).IsSurfaceValid :=
      sourceRotation.isSurfaceValid valid
    let witness :=
      BoundaryBlockCommute.exists_negativeNormalizationEquivalent
        step.outer step.carrier step.hole
        step.outerNegative step.holeNegative
        (expand step.insideTokens)
        (expand step.outsideTokens)
        step.carrier_ne_hole step.carrier_ne_outer
        step.carrier_not_mem_inside
        step.carrier_not_mem_outside validSourceWord
    let validTargetWord := Classical.choose witness
    have hequivalentWord := Classical.choose_spec witness
    have htarget :
        expand step.targetTokens =
          BoundaryBlockCommute.negativeTargetWord
            step.outer step.carrier step.hole
            step.outerNegative step.holeNegative
            (expand step.insideTokens)
            (expand step.outsideTokens) := by
      simpa [hnegative] using step.expand_targetTokens
    have targetValid :
        (oneFace
          (expand
            step.targetTokens)).IsSurfaceValid := by
      rw [htarget]
      exact validTargetWord
    refine
      { targetValid := targetValid
        targetSeparated :=
          step.targetTokens_isSeparated separated
        targetClassified :=
          step.targetTokens_allClassified classified
        targetProtectedNodup :=
          step.targetTokens_protectedNames_nodup
            protectedNodup
        equivalent := ?_ }
    have hrotation :
        NormalizationEquivalent
          ⟨oneFace
            (expand tokens), valid⟩
          ⟨oneFace
            (BoundaryBlockCommute.negativeSourceWord
              step.outer step.carrier step.hole
              step.outerNegative step.holeNegative
              (expand step.insideTokens)
              (expand step.outsideTokens)),
            validSourceWord⟩ :=
      NormalizationEquivalent.ofSignedIso sourceRotation
    have hchain := hrotation.trans hequivalentWord
    simpa only [htarget] using hchain
end MarkedBoundaryBlockCommute
structure MarkedCrosscapBlockCommuteResult {n : ℕ}
    {tokens : MarkedWord n}
    (commute : MarkedCrosscapBlockCommute tokens)
    (valid :
      (oneFace
        (expand tokens)).IsSurfaceValid) :
    Prop where
  targetValid :
    (oneFace
      (expand commute.targetTokens)).IsSurfaceValid
  targetSeparated :
    IsSeparated commute.targetTokens
  targetClassified :
    AllClassified commute.targetTokens
  targetProtectedNodup :
    (protectedNames
      commute.targetTokens).Nodup
  equivalent :
    NormalizationEquivalent
      ⟨oneFace (expand tokens), valid⟩
      ⟨oneFace
        (expand commute.targetTokens),
        targetValid⟩
namespace MarkedCrosscapBlockCommute
theorem commute {n : ℕ}
    {tokens : MarkedWord n}
    (step : MarkedCrosscapBlockCommute tokens)
    (separated : IsSeparated tokens)
    (classified : AllClassified tokens)
    (protectedNodup :
      (protectedNames tokens).Nodup)
    (valid :
      (oneFace
        (expand tokens)).IsSurfaceValid) :
    MarkedCrosscapBlockCommuteResult step valid := by
  let sourceRotation :=
    oneFaceSignedIsoOfIsRotated
      step.expand_isRotated_sourceWord
  let validSourceWord :
      (oneFace
        (CrosscapBlockCommute.sourceWord
          step.outer step.carrier
          step.outerNegative step.carrierNegative
          (expand step.insideTokens)
          (expand
            step.outsideTokens))).IsSurfaceValid :=
    sourceRotation.isSurfaceValid valid
  let witness :=
    CrosscapBlockCommute.exists_normalizationEquivalent
      step.outer step.carrier
      step.outerNegative step.carrierNegative
      (expand step.insideTokens)
      (expand step.outsideTokens)
      step.carrier_ne_outer
      step.carrier_not_mem_inside
      step.carrier_not_mem_outside
      step.outer_not_mem_inside
      step.outer_not_mem_outside
      validSourceWord
  let validTargetWord := Classical.choose witness
  have hequivalentWord :=
    Classical.choose_spec witness
  have htarget :
      expand step.targetTokens =
        CrosscapBlockCommute.targetWord
          step.outer step.carrier
          step.outerNegative step.carrierNegative
          (expand step.insideTokens)
          (expand
            step.outsideTokens) :=
    step.expand_targetTokens
  have targetValid :
      (oneFace
        (expand
          step.targetTokens)).IsSurfaceValid := by
    rw [htarget]
    exact validTargetWord
  refine
    { targetValid := targetValid
      targetSeparated :=
        step.targetTokens_isSeparated separated
      targetClassified :=
        step.targetTokens_allClassified classified
      targetProtectedNodup :=
        step.targetTokens_protectedNames_nodup
          protectedNodup
      equivalent := ?_ }
  have hrotation :
      NormalizationEquivalent
        ⟨oneFace
          (expand tokens), valid⟩
        ⟨oneFace
          (CrosscapBlockCommute.sourceWord
            step.outer step.carrier
            step.outerNegative step.carrierNegative
            (expand step.insideTokens)
            (expand
              step.outsideTokens)),
          validSourceWord⟩ :=
    NormalizationEquivalent.ofSignedIso sourceRotation
  have hchain := hrotation.trans hequivalentWord
  simpa only [htarget] using hchain
end MarkedCrosscapBlockCommute
structure MarkedHandleBlockCommuteResult {n : ℕ}
    {tokens : MarkedWord n}
    (commute : MarkedHandleBlockCommute tokens)
    (valid :
      (oneFace
        (expand tokens)).IsSurfaceValid) :
    Prop where
  targetValid :
    (oneFace
      (expand commute.targetTokens)).IsSurfaceValid
  targetSeparated :
    IsSeparated commute.targetTokens
  targetClassified :
    AllClassified commute.targetTokens
  targetProtectedNodup :
    (protectedNames
      commute.targetTokens).Nodup
  equivalent :
    NormalizationEquivalent
      ⟨oneFace (expand tokens), valid⟩
      ⟨oneFace
        (expand commute.targetTokens),
        targetValid⟩
namespace MarkedHandleBlockCommute
theorem commute {n : ℕ}
    {tokens : MarkedWord n}
    (step : MarkedHandleBlockCommute tokens)
    (separated : IsSeparated tokens)
    (classified : AllClassified tokens)
    (protectedNodup :
      (protectedNames tokens).Nodup)
    (valid :
      (oneFace
        (expand tokens)).IsSurfaceValid) :
    MarkedHandleBlockCommuteResult step valid := by
  let sourceRotation :=
    oneFaceSignedIsoOfIsRotated
      step.expand_isRotated_sourceWord
  let validSourceWord :
      (oneFace
        (HandleBlockCommute.sourceWord
          step.outer step.first step.second
          step.outerNegative
          (expand step.insideTokens)
          (expand
            step.outsideTokens))).IsSurfaceValid :=
    sourceRotation.isSurfaceValid valid
  let witness :=
    HandleBlockCommute.exists_normalizationEquivalent
      step.outer step.first step.second
      step.outerNegative
      (expand step.insideTokens)
      (expand step.outsideTokens)
      step.first_ne_second
      step.first_ne_outer step.second_ne_outer
      step.first_not_mem_inside
      step.first_not_mem_outside
      step.second_not_mem_inside
      step.second_not_mem_outside
      step.outer_not_mem_inside
      step.outer_not_mem_outside
      validSourceWord
  let validTargetWord := Classical.choose witness
  have hequivalentWord :=
    Classical.choose_spec witness
  have htarget :
      expand step.targetTokens =
        HandleBlockCommute.targetWord
          step.outer step.first step.second
          step.outerNegative
          (expand step.insideTokens)
          (expand
            step.outsideTokens) :=
    step.expand_targetTokens
  have targetValid :
      (oneFace
        (expand
          step.targetTokens)).IsSurfaceValid := by
    rw [htarget]
    exact validTargetWord
  refine
    { targetValid := targetValid
      targetSeparated :=
        step.targetTokens_isSeparated separated
      targetClassified :=
        step.targetTokens_allClassified classified
      targetProtectedNodup :=
        step.targetTokens_protectedNames_nodup
          protectedNodup
      equivalent := ?_ }
  have hrotation :
      NormalizationEquivalent
        ⟨oneFace
          (expand tokens), valid⟩
        ⟨oneFace
          (HandleBlockCommute.sourceWord
            step.outer step.first step.second
            step.outerNegative
            (expand step.insideTokens)
            (expand
              step.outsideTokens)),
          validSourceWord⟩ :=
    NormalizationEquivalent.ofSignedIso sourceRotation
  have hchain := hrotation.trans hequivalentWord
  simpa only [htarget] using hchain
end MarkedHandleBlockCommute
structure MarkedBoundaryPairContractionResult {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (contraction : MarkedBoundaryPairContraction tokens)
    (valid :
      (oneFace
        (expand tokens)).IsSurfaceValid) :
    Prop where
  targetValid :
    (oneFace
      (expand
        contraction.targetTokens)).IsSurfaceValid
  targetSeparated :
    IsSeparated contraction.targetTokens
  targetClassified :
    AllClassified contraction.targetTokens
  targetProtectedNodup :
    (protectedNames
      contraction.targetTokens).Nodup
  equivalent :
    NormalizationEquivalent
      ⟨oneFace (expand tokens), valid⟩
      ⟨oneFace
        (expand contraction.targetTokens),
        targetValid⟩
namespace MarkedBoundaryPairContraction
theorem contract {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (step : MarkedBoundaryPairContraction tokens)
    (separated : IsSeparated tokens)
    (classified : AllClassified tokens)
    (protectedNodup : (protectedNames tokens).Nodup)
    (valid : (oneFace (expand tokens)).IsSurfaceValid) :
    MarkedBoundaryPairContractionResult step valid := by
  let sourceRotation :=
    oneFaceSignedIsoOfIsRotated step.expand_isRotated_sourceWord
  let validSourceWord :
      (oneFace
        (BoundaryPairContraction.sourceWord
          step.first step.second
          step.firstNegative step.secondNegative
          (expand step.tailTokens))).IsSurfaceValid :=
    sourceRotation.isSurfaceValid valid
  let witness :=
    BoundaryPairContraction.exists_normalizationEquivalent
      step.first step.second step.firstNegative step.secondNegative
      (expand step.tailTokens)
      step.first_ne_second step.first_not_mem_tail step.second_not_mem_tail validSourceWord
  let validTargetWord := Classical.choose witness
  have hequivalentWord :=
    Classical.choose_spec witness
  have htarget :
      expand step.targetTokens =
        BoundaryPairContraction.targetWord
          step.first step.second step.first_ne_second
          (expand step.tailTokens) :=
    step.expand_targetTokens
  have targetValid :
      (oneFace (expand step.targetTokens)).IsSurfaceValid := by
    rw [htarget]
    exact validTargetWord
  refine
    { targetValid := targetValid
      targetSeparated := step.targetTokens_isSeparated separated
      targetClassified := step.targetTokens_allClassified classified
      targetProtectedNodup :=
        step.targetTokens_protectedNames_nodup protectedNodup
      equivalent := ?_ }
  have hrotation :
      NormalizationEquivalent
        ⟨oneFace
          (expand tokens), valid⟩
        ⟨oneFace
          (BoundaryPairContraction.sourceWord
            step.first step.second
            step.firstNegative step.secondNegative
            (expand step.tailTokens)), validSourceWord⟩ :=
    NormalizationEquivalent.ofSignedIso sourceRotation
  have hchain := hrotation.trans hequivalentWord
  simpa only [htarget] using hchain
end MarkedBoundaryPairContraction
structure MarkedResidualPairShortening {n : ℕ}
    {tokens : MarkedWord n}
    (pair : MarkedResidualCancellablePair tokens)
    (state : MarkedExecutionState tokens) where
  targetEdgeCount : ℕ
  targetTokens : MarkedWord targetEdgeCount
  targetPair :
    MarkedResidualCancellablePair targetTokens
  targetState : MarkedExecutionState targetTokens
  targetProtectedNonempty :
    protectedNames targetTokens ≠ []
  equivalent :
    NormalizationEquivalent
      ⟨oneFace (expand tokens),
        state.valid⟩
      ⟨oneFace
        (expand targetTokens),
        targetState.valid⟩
  residualLengthEq :
    (residualDarts targetTokens).length =
      (residualDarts tokens).length
  rawBoundaryCountTailEq :
    rawBoundaryCount
        targetPair.tailTokens =
      rawBoundaryCount pair.tailTokens
  betweenLengthLt :
    targetPair.betweenTokens.length <
      pair.betweenTokens.length
namespace MarkedResidualPairShortening
def prepend {n m : ℕ}
    {tokens : MarkedWord n}
    (pair : MarkedResidualCancellablePair tokens)
    (state : MarkedExecutionState tokens)
    {middleTokens : MarkedWord m}
    (middlePair :
      MarkedResidualCancellablePair middleTokens)
    (middleState : MarkedExecutionState middleTokens)
    (stepEquivalent :
      NormalizationEquivalent
        ⟨oneFace (expand tokens),
          state.valid⟩
        ⟨oneFace
          (expand middleTokens),
          middleState.valid⟩)
    (residualLengthEq :
      (residualDarts middleTokens).length =
        (residualDarts tokens).length)
    (betweenLengthEq :
      middlePair.betweenTokens.length =
        pair.betweenTokens.length)
    (rawBoundaryCountTailEq :
      rawBoundaryCount
          middlePair.tailTokens =
        rawBoundaryCount pair.tailTokens)
    (tail :
      MarkedResidualPairShortening middlePair middleState) :
    MarkedResidualPairShortening pair state where
  targetEdgeCount := tail.targetEdgeCount
  targetTokens := tail.targetTokens
  targetPair := tail.targetPair
  targetState := tail.targetState
  targetProtectedNonempty :=
    tail.targetProtectedNonempty
  equivalent := stepEquivalent.trans tail.equivalent
  residualLengthEq :=
    tail.residualLengthEq.trans residualLengthEq
  rawBoundaryCountTailEq :=
    tail.rawBoundaryCountTailEq.trans rawBoundaryCountTailEq
  betweenLengthLt := by
    rw [← betweenLengthEq]
    exact tail.betweenLengthLt
end MarkedResidualPairShortening
structure MarkedResidualPairRotation {n : ℕ}
    {tokens : MarkedWord n}
    (pair : MarkedResidualCancellablePair tokens)
    (state : MarkedExecutionState tokens) where
  targetTokens : MarkedWord n
  targetPair :
    MarkedResidualCancellablePair targetTokens
  targetState : MarkedExecutionState targetTokens
  targetProtectedNonempty :
    protectedNames targetTokens ≠ []
  equivalent :
    NormalizationEquivalent
      ⟨oneFace (expand tokens),
        state.valid⟩
      ⟨oneFace
        (expand targetTokens),
        targetState.valid⟩
  residualLengthEq :
    (residualDarts targetTokens).length =
      (residualDarts tokens).length
  rawBoundaryCountTailEq :
    rawBoundaryCount
        targetPair.tailTokens =
      rawBoundaryCount pair.tailTokens
  betweenLengthEq :
    targetPair.betweenTokens.length =
      pair.betweenTokens.length
namespace MarkedResidualCancellablePair
noncomputable def rotateBoundaryAtom {n : ℕ}
    {tokens : MarkedWord n}
    (pair : MarkedResidualCancellablePair tokens)
    (state : MarkedExecutionState tokens)
    (protectedNonempty :
      protectedNames tokens ≠ [])
    (hole : Fin n) (holeNegative : Bool)
    (insideTokens : MarkedWord n)
    (hbetween :
      pair.betweenTokens =
        .extracted (.boundary hole holeNegative) ::
          insideTokens) :
    MarkedResidualPairRotation pair state := by
  cases n with
  | zero =>
      exact Fin.elim0 hole
  | succ k =>
      let step :=
        pair.toBoundaryAtomRotateOfValid hole holeNegative
          insideTokens hbetween state.valid
      have stepInside : step.insideTokens = insideTokens := rfl
      let execution :=
        step.rotate state.separated state.classified
          state.protectedNodup state.valid
      let targetPair := step.targetPair
      refine
        { targetTokens := step.targetTokens
          targetPair := targetPair
          targetState :=
            { valid := execution.targetValid
              separated := execution.targetSeparated
              classified := execution.targetClassified
              protectedNodup :=
                execution.targetProtectedNodup }
          targetProtectedNonempty :=
            protectedNames_ne_nil_of_perm
              protectedNonempty step.perm_targetTokens
          equivalent := execution.equivalent
          residualLengthEq :=
            residualDarts_length_of_perm
              step.perm_targetTokens
          rawBoundaryCountTailEq := rfl
          betweenLengthEq := by
            rw [hbetween]
            dsimp [targetPair,
              MarkedBoundaryAtomRotate.targetPair]
            simp [stepInside] }
@[simp]
theorem rotateBoundaryAtom_targetPair_betweenTokens {n : ℕ}
    {tokens : MarkedWord n}
    (pair : MarkedResidualCancellablePair tokens)
    (state : MarkedExecutionState tokens)
    (protectedNonempty :
      protectedNames tokens ≠ [])
    (hole : Fin n) (holeNegative : Bool)
    (insideTokens : MarkedWord n)
    (hbetween :
      pair.betweenTokens =
        .extracted (.boundary hole holeNegative) ::
          insideTokens) :
    (pair.rotateBoundaryAtom state protectedNonempty
        hole holeNegative insideTokens hbetween).targetPair.betweenTokens =
      insideTokens ++
        [.extracted (.boundary hole holeNegative)] := by
  cases n with
  | zero =>
      exact Fin.elim0 hole
  | succ k =>
      rfl
noncomputable def shortenBoundaryBlock {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (state : MarkedExecutionState tokens)
    (protectedNonempty :
      protectedNames tokens ≠ [])
    (carrier hole : Fin (n + 1))
    (carrierNegative holeNegative : Bool)
    (insideTokens : MarkedWord (n + 1))
    (hbetween :
      pair.betweenTokens =
        .completed (.boundary carrier hole
          carrierNegative holeNegative) ::
          insideTokens) :
    MarkedResidualPairShortening pair state := by
  have residualInside :
      residualDarts insideTokens = [] := by
    have h := pair.residual_between
    rw [hbetween] at h
    simpa using h
  let step :=
    pair.toBoundaryBlockCommuteOfValid carrier hole
      carrierNegative holeNegative insideTokens
      hbetween state.valid
  have stepInside : step.insideTokens = insideTokens := by
    exact pair.toBoundaryBlockCommuteOfValid_insideTokens carrier hole
      carrierNegative holeNegative insideTokens hbetween state.valid
  have stepOutside :
      step.outsideTokens = pair.tailTokens := by
    exact pair.toBoundaryBlockCommuteOfValid_outsideTokens carrier hole
      carrierNegative holeNegative insideTokens hbetween state.valid
  let execution :=
    step.commute state.separated state.classified
      state.protectedNodup state.valid
  let targetPair := step.targetPair residualInside
  refine
    { targetEdgeCount := n + 1
      targetTokens := step.targetTokens
      targetPair := targetPair
      targetState :=
        { valid := execution.targetValid
          separated := execution.targetSeparated
          classified := execution.targetClassified
          protectedNodup :=
            execution.targetProtectedNodup }
      targetProtectedNonempty :=
        protectedNames_ne_nil_of_perm
          protectedNonempty step.perm_targetTokens
      equivalent := execution.equivalent
      residualLengthEq := ?_
      rawBoundaryCountTailEq := by
        dsimp [targetPair,
          MarkedBoundaryBlockCommute.targetPair]
        rw [stepOutside]
        simp [rawBoundaryCount]
      betweenLengthLt := ?_ }
  · rw [targetPair.residualDarts_length_eq,
      pair.residualDarts_length_eq]
    dsimp [targetPair,
      MarkedBoundaryBlockCommute.targetPair]
    simp [stepOutside]
  · rw [hbetween]
    dsimp [targetPair,
      MarkedBoundaryBlockCommute.targetPair]
    simp [stepInside]
noncomputable def shortenCrosscapBlock {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (state : MarkedExecutionState tokens)
    (carrier : Fin (n + 1))
    (carrierNegative : Bool)
    (insideTokens : MarkedWord (n + 1))
    (hbetween :
      pair.betweenTokens =
        .completed (.crosscap carrier
          carrierNegative) ::
          insideTokens) :
    MarkedResidualPairShortening pair state := by
  have residualInside :
      residualDarts insideTokens = [] := by
    have h := pair.residual_between
    rw [hbetween] at h
    simpa using h
  let step :=
    pair.toCrosscapBlockCommuteOfValid carrier
      carrierNegative insideTokens hbetween state.valid
  have stepInside : step.insideTokens = insideTokens := by
    exact pair.toCrosscapBlockCommuteOfValid_insideTokens carrier carrierNegative
      insideTokens hbetween state.valid
  have stepOutside :
      step.outsideTokens = pair.tailTokens := by
    exact pair.toCrosscapBlockCommuteOfValid_outsideTokens carrier carrierNegative
      insideTokens hbetween state.valid
  let execution :=
    step.commute state.separated state.classified
      state.protectedNodup state.valid
  let targetPair := step.targetPair residualInside
  refine
    { targetEdgeCount := n + 1
      targetTokens := step.targetTokens
      targetPair := targetPair
      targetState :=
        { valid := execution.targetValid
          separated := execution.targetSeparated
          classified := execution.targetClassified
          protectedNodup :=
            execution.targetProtectedNodup }
      targetProtectedNonempty := by
        simp [step, MarkedCrosscapBlockCommute.targetTokens,
          CompletedBlock.names]
      equivalent := execution.equivalent
      residualLengthEq := ?_
      rawBoundaryCountTailEq := by
        dsimp [targetPair,
          MarkedCrosscapBlockCommute.targetPair]
        rw [stepOutside]
        simp [rawBoundaryCount]
      betweenLengthLt := ?_ }
  · rw [targetPair.residualDarts_length_eq,
      pair.residualDarts_length_eq]
    dsimp [targetPair,
      MarkedCrosscapBlockCommute.targetPair]
    simp [stepOutside, inverseWord_length]
  · rw [hbetween]
    dsimp [targetPair,
      MarkedCrosscapBlockCommute.targetPair]
    simp [stepInside]
noncomputable def shortenHandleBlock {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (state : MarkedExecutionState tokens)
    (protectedNonempty :
      protectedNames tokens ≠ [])
    (first second : Fin (n + 1))
    (insideTokens : MarkedWord (n + 1))
    (hbetween :
      pair.betweenTokens =
        .completed (.handle first second) ::
          insideTokens) :
    MarkedResidualPairShortening pair state := by
  have residualInside :
      residualDarts insideTokens = [] := by
    have h := pair.residual_between
    rw [hbetween] at h
    simpa using h
  let step :=
    pair.toHandleBlockCommuteOfValid first second
      insideTokens hbetween state.valid
  have stepInside : step.insideTokens = insideTokens := by
    exact pair.toHandleBlockCommuteOfValid_insideTokens first second insideTokens
      hbetween state.valid
  have stepOutside :
      step.outsideTokens = pair.tailTokens := by
    exact pair.toHandleBlockCommuteOfValid_outsideTokens first second insideTokens
      hbetween state.valid
  let execution :=
    step.commute state.separated state.classified
      state.protectedNodup state.valid
  let targetPair := step.targetPair residualInside
  refine
    { targetEdgeCount := n + 1
      targetTokens := step.targetTokens
      targetPair := targetPair
      targetState :=
        { valid := execution.targetValid
          separated := execution.targetSeparated
          classified := execution.targetClassified
          protectedNodup :=
            execution.targetProtectedNodup }
      targetProtectedNonempty :=
        protectedNames_ne_nil_of_perm
          protectedNonempty step.perm_targetTokens
      equivalent := execution.equivalent
      residualLengthEq := ?_
      rawBoundaryCountTailEq := by
        dsimp [targetPair,
          MarkedHandleBlockCommute.targetPair]
        rw [stepOutside]
        simp [rawBoundaryCount]
      betweenLengthLt := ?_ }
  · rw [targetPair.residualDarts_length_eq,
      pair.residualDarts_length_eq]
    dsimp [targetPair,
      MarkedHandleBlockCommute.targetPair]
    simp [stepOutside]
  · rw [hbetween]
    dsimp [targetPair,
      MarkedHandleBlockCommute.targetPair]
    simp [stepInside]
noncomputable def shortenBoundaryPair {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (state : MarkedExecutionState tokens)
    (first second : Fin (n + 1))
    (firstNegative secondNegative : Bool)
    (insideTokens : MarkedWord (n + 1))
    (hbetween :
      pair.betweenTokens =
        [.extracted (.boundary first firstNegative),
          .extracted (.boundary second secondNegative)] ++
          insideTokens) :
    MarkedResidualPairShortening pair state := by
  let step :=
    pair.toBoundaryPairContraction first second
      firstNegative secondNegative insideTokens hbetween
      state.separated state.protectedNodup
  let execution :=
    step.contract state.separated state.classified
      state.protectedNodup state.valid
  let targetPair :=
    pair.boundaryContractionTargetPair first second
      firstNegative secondNegative insideTokens hbetween
      state.separated state.protectedNodup
  refine
    { targetEdgeCount := n
      targetTokens := step.targetTokens
      targetPair := targetPair
      targetState :=
        { valid := execution.targetValid
          separated := execution.targetSeparated
          classified := execution.targetClassified
          protectedNodup :=
            execution.targetProtectedNodup }
      targetProtectedNonempty := by
        simp [step,
          MarkedBoundaryPairContraction.targetTokens,
          ExtractedBlock.edges]
      equivalent := execution.equivalent
      residualLengthEq :=
        step.residualDarts_targetTokens_length_eq
      rawBoundaryCountTailEq := by
        change
          rawBoundaryCount
              (lowerTokensAvoiding second
                pair.tailTokens _) =
            rawBoundaryCount pair.tailTokens
        exact
          rawBoundaryCount_lowerTokensAvoiding
            second pair.tailTokens _
      betweenLengthLt :=
        pair.boundaryContractionTargetPair_between_length_lt
          first second firstNegative secondNegative
          insideTokens hbetween state.separated
          state.protectedNodup }
private noncomputable def shortenCompletedBlock {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (state : MarkedExecutionState tokens)
    (protectedNonempty : protectedNames tokens ≠ [])
    (block : CompletedBlock (n + 1))
    (insideTokens : MarkedWord (n + 1))
    (hbetween : pair.betweenTokens = .completed block :: insideTokens) :
    MarkedResidualPairShortening pair state := by
  cases block with
  | boundary carrier hole carrierNegative holeNegative =>
      exact pair.shortenBoundaryBlock state protectedNonempty carrier hole carrierNegative
        holeNegative insideTokens hbetween
  | crosscap carrier carrierNegative =>
      exact pair.shortenCrosscapBlock state carrier carrierNegative insideTokens hbetween
  | handle first second =>
      exact pair.shortenHandleBlock state protectedNonempty first second insideTokens hbetween
private noncomputable def shortenBoundaryThenCompletedBlock {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (state : MarkedExecutionState tokens)
    (protectedNonempty : protectedNames tokens ≠ [])
    (hole : Fin (n + 1)) (holeNegative : Bool)
    (block : CompletedBlock (n + 1))
    (remainingTokens : MarkedWord (n + 1))
    (hbetween :
      pair.betweenTokens =
        .extracted (.boundary hole holeNegative) :: .completed block :: remainingTokens) :
    MarkedResidualPairShortening pair state := by
  let insideTokens := .completed block :: remainingTokens
  have hrotate :
      pair.betweenTokens = .extracted (.boundary hole holeNegative) :: insideTokens := by
    exact hbetween
  let rotation :=
    pair.rotateBoundaryAtom state protectedNonempty hole holeNegative insideTokens hrotate
  let rotatedInsideTokens :=
    remainingTokens ++
      [(.extracted (.boundary hole holeNegative) : ReductionToken (n + 1))]
  have hrotationBetween :
      rotation.targetPair.betweenTokens = .completed block :: rotatedInsideTokens := by
    calc
      rotation.targetPair.betweenTokens =
          insideTokens ++ [.extracted (.boundary hole holeNegative)] :=
        pair.rotateBoundaryAtom_targetPair_betweenTokens state protectedNonempty hole
          holeNegative insideTokens hrotate
      _ = .completed block :: rotatedInsideTokens := by
        simp [insideTokens, rotatedInsideTokens]
  let shorteningAfter :=
    shortenCompletedBlock rotation.targetPair rotation.targetState
      rotation.targetProtectedNonempty block rotatedInsideTokens hrotationBetween
  exact MarkedResidualPairShortening.prepend pair state rotation.targetPair rotation.targetState
    rotation.equivalent rotation.residualLengthEq rotation.betweenLengthEq
    rotation.rawBoundaryCountTailEq shorteningAfter
end MarkedResidualCancellablePair
structure MarkedResidualPairResolution {n : ℕ}
    {tokens : MarkedWord n}
    (pair : MarkedResidualCancellablePair tokens)
    (state : MarkedExecutionState tokens) where
  targetEdgeCount : ℕ
  targetTokens : MarkedWord targetEdgeCount
  targetState : MarkedExecutionState targetTokens
  targetProtectedNonempty :
    protectedNames targetTokens ≠ []
  equivalent :
    NormalizationEquivalent
      ⟨oneFace (expand tokens),
        state.valid⟩
      ⟨oneFace
        (expand targetTokens),
        targetState.valid⟩
  residualLengthEqTail :
    (residualDarts targetTokens).length =
      (residualDarts pair.tailTokens).length
  rawBoundaryCountEqTail :
    rawBoundaryCount targetTokens =
      rawBoundaryCount pair.tailTokens
  residualLengthLt :
    (residualDarts targetTokens).length <
      (residualDarts tokens).length
namespace MarkedResidualPairResolution
def prepend {n m : ℕ}
    {tokens : MarkedWord n}
    (pair : MarkedResidualCancellablePair tokens)
    (state : MarkedExecutionState tokens)
    {middleTokens : MarkedWord m}
    (middlePair :
      MarkedResidualCancellablePair middleTokens)
    (middleState : MarkedExecutionState middleTokens)
    (stepEquivalent :
      NormalizationEquivalent
        ⟨oneFace (expand tokens),
          state.valid⟩
        ⟨oneFace
          (expand middleTokens),
          middleState.valid⟩)
    (residualLengthEq :
      (residualDarts middleTokens).length =
        (residualDarts tokens).length)
    (rawBoundaryCountTailEq :
      rawBoundaryCount
          middlePair.tailTokens =
        rawBoundaryCount pair.tailTokens)
    (tail :
      MarkedResidualPairResolution middlePair middleState) :
    MarkedResidualPairResolution pair state where
  targetEdgeCount := tail.targetEdgeCount
  targetTokens := tail.targetTokens
  targetState := tail.targetState
  targetProtectedNonempty :=
    tail.targetProtectedNonempty
  equivalent := stepEquivalent.trans tail.equivalent
  residualLengthEqTail := by
    rw [tail.residualLengthEqTail]
    have hsource := pair.residualDarts_length_eq
    have hmiddle := middlePair.residualDarts_length_eq
    omega
  rawBoundaryCountEqTail :=
    tail.rawBoundaryCountEqTail.trans rawBoundaryCountTailEq
  residualLengthLt := by
    rw [← residualLengthEq]
    exact tail.residualLengthLt
end MarkedResidualPairResolution
namespace MarkedResidualCancellablePair
noncomputable def resolveAdjacent {n : ℕ}
    {tokens : MarkedWord n}
    (pair : MarkedResidualCancellablePair tokens)
    (state : MarkedExecutionState tokens)
    (protectedNonempty :
      protectedNames tokens ≠ [])
    (hempty : pair.betweenTokens = []) :
    MarkedResidualPairResolution pair state := by
  cases n with
  | zero =>
      exact Fin.elim0 pair.edge
  | succ k =>
      let adjacent := pair.toAdjacent hempty
      have tailProtectedNonempty :
          protectedNames
              adjacent.tailTokens ≠ [] := by
        have hlength :=
          (protectedNames_isRotated
            adjacent.rotated).perm.length_eq
        have hlength' :
            (protectedNames tokens).length =
              (protectedNames
                adjacent.tailTokens).length := by
          simpa using hlength
        intro htail
        apply protectedNonempty
        apply List.length_eq_zero_iff.mp
        rw [hlength', htail]
        rfl
      have tail_nonempty :
          expand adjacent.tailTokens ≠ [] := by
        intro hexpand
        cases hnames :
            protectedNames
              adjacent.tailTokens with
        | nil =>
            exact tailProtectedNonempty hnames
        | cons edge edges =>
            have hedgeNames :
                edge ∈
                  protectedNames
                    adjacent.tailTokens := by
              simp [hnames]
            have hedgeProtected :
                edge ∈
                  protectedEdges
                    adjacent.tailTokens :=
              (mem_protectedNames_iff_mem_protectedEdges
                adjacent.tailTokens edge).mp hedgeNames
            have hedgeExpand :
                edge ∈
                  (expand
                    adjacent.tailTokens).map edgeOfDart :=
              (mem_map_edgeOfDart_expand_iff
                adjacent.tailTokens edge).mpr
                  (Or.inr hedgeProtected)
            simp [hexpand] at hedgeExpand
      let execution :=
        adjacent.cancel state.separated state.classified
          state.protectedNodup state.valid tail_nonempty
      let targetTokens :=
        adjacent.cancellationTargetTokens state.valid
      have targetProtectedNonempty :
          protectedNames targetTokens ≠ [] := by
        intro htarget
        have hrestore :=
          protectedNames_lowerTokensAvoiding_map_restoreEdge
            adjacent.edge adjacent.tailTokens
              (adjacent.edge_not_mem_tailTokens state.valid)
        change
          (protectedNames targetTokens).map
              (Cancellation.restoreEdge adjacent.edge) =
            protectedNames
              adjacent.tailTokens at hrestore
        rw [htarget] at hrestore
        exact tailProtectedNonempty (by simpa using hrestore.symm)
      have hrestore :=
        residualEdges_lowerTokensAvoiding_map_restoreEdge
          adjacent.edge adjacent.tailTokens
            (adjacent.edge_not_mem_tailTokens state.valid)
      have htargetLength :
          (residualDarts targetTokens).length =
            (residualDarts
              pair.tailTokens).length := by
        have hlength := congrArg List.length hrestore
        have hlowered :
            (residualDarts targetTokens).length =
              (residualDarts
                adjacent.tailTokens).length := by
          simpa [targetTokens,
            MarkedCancellablePair.cancellationTargetTokens] using
              hlength
        exact hlowered
      refine
        { targetEdgeCount := k
          targetTokens := targetTokens
          targetState :=
            { valid := execution.targetValid
              separated := execution.targetSeparated
              classified := execution.targetClassified
              protectedNodup :=
                execution.targetProtectedNodup }
          targetProtectedNonempty := targetProtectedNonempty
          equivalent := execution.equivalent
          residualLengthEqTail := htargetLength
          rawBoundaryCountEqTail := by
            change
              rawBoundaryCount
                  (lowerTokensAvoiding
                    pair.edge pair.tailTokens _) =
                rawBoundaryCount pair.tailTokens
            exact
              rawBoundaryCount_lowerTokensAvoiding
                pair.edge pair.tailTokens _
          residualLengthLt := ?_ }
      rw [htargetLength, pair.residualDarts_length_eq]
      omega
noncomputable def resolveBoundary {n : ℕ}
    {tokens : MarkedWord (n + 1)}
    (pair : MarkedResidualCancellablePair tokens)
    (state : MarkedExecutionState tokens)
    (hole : Fin (n + 1)) (holeNegative : Bool)
    (hbetween :
      pair.betweenTokens =
        [.extracted (.boundary hole holeNegative)]) :
    MarkedResidualPairResolution pair state := by
  let closure :=
    pair.toBoundaryClosure hole holeNegative hbetween
  let execution :=
    closure.close state.separated state.classified
      state.protectedNodup state.valid
  refine
    { targetEdgeCount := n + 1
      targetTokens := closure.targetTokens
      targetState :=
        { valid := execution.targetValid
          separated := execution.targetSeparated
          classified := execution.targetClassified
          protectedNodup :=
            execution.targetProtectedNodup }
      targetProtectedNonempty := by
        simp [closure, MarkedBoundaryClosure.targetTokens,
          CompletedBlock.names]
      equivalent := execution.equivalent
      residualLengthEqTail := by
        simp [closure, MarkedBoundaryClosure.targetTokens,
          MarkedResidualCancellablePair.toBoundaryClosure]
      rawBoundaryCountEqTail := by
        simp [closure, MarkedBoundaryClosure.targetTokens,
          MarkedResidualCancellablePair.toBoundaryClosure,
          rawBoundaryCount]
      residualLengthLt := ?_ }
  rw [pair.residualDarts_length_eq]
  simp [closure, MarkedBoundaryClosure.targetTokens,
    MarkedResidualCancellablePair.toBoundaryClosure]
private inductive CertifiedResolutionStep {n : ℕ}
    {tokens : MarkedWord n}
    (pair : MarkedResidualCancellablePair tokens)
    (state : MarkedExecutionState tokens) : Type
  | resolved (resolution : MarkedResidualPairResolution pair state)
  | shortened (shortening : MarkedResidualPairShortening pair state)
private noncomputable def nextResolutionStep {n : ℕ}
    {tokens : MarkedWord n}
    (pair : MarkedResidualCancellablePair tokens)
    (state : MarkedExecutionState tokens)
    (protectedNonempty : protectedNames tokens ≠ []) :
    CertifiedResolutionStep pair state := by
  cases n with
  | zero => exact Fin.elim0 pair.edge
  | succ k =>
      cases pair.classifiedDisposition state.classified with
      | adjacent hempty =>
          exact .resolved (pair.resolveAdjacent state protectedNonempty hempty)
      | boundary hole holeNegative hbetween =>
          exact .resolved (pair.resolveBoundary state hole holeNegative hbetween)
      | structured first rest hbetween =>
          cases first with
          | completed block =>
              let insideTokens := rest.map ofProtectedAtom
              have hbetween' : pair.betweenTokens = .completed block :: insideTokens := by
                simpa [insideTokens, ofProtectedAtom] using hbetween
              exact .shortened
                (shortenCompletedBlock pair state protectedNonempty block insideTokens hbetween')
          | boundary hole holeNegative =>
              cases rest with
              | nil =>
                  exact .resolved (pair.resolveBoundary state hole holeNegative (by
                    simpa [ofProtectedAtom] using hbetween))
              | cons second restTail =>
                  let remainingTokens := restTail.map ofProtectedAtom
                  cases second with
                  | boundary secondHole secondNegative =>
                      have hbetween' :
                          pair.betweenTokens =
                            [.extracted (.boundary hole holeNegative),
                              .extracted (.boundary secondHole secondNegative)] ++
                              remainingTokens := by
                        simpa [remainingTokens, ofProtectedAtom] using hbetween
                      exact .shortened
                        (pair.shortenBoundaryPair state hole secondHole holeNegative secondNegative
                          remainingTokens hbetween')
                  | completed block =>
                      have hbetween' :
                          pair.betweenTokens =
                            .extracted (.boundary hole holeNegative) ::
                              .completed block :: remainingTokens := by
                        simpa [remainingTokens, ofProtectedAtom] using hbetween
                      exact .shortened
                        (shortenBoundaryThenCompletedBlock pair state protectedNonempty hole
                          holeNegative block remainingTokens hbetween')
private def finishShorteningResolution {n : ℕ}
    {tokens : MarkedWord n}
    {pair : MarkedResidualCancellablePair tokens}
    {state : MarkedExecutionState tokens}
    (shortening : MarkedResidualPairShortening pair state)
    (tail : MarkedResidualPairResolution shortening.targetPair shortening.targetState) :
    MarkedResidualPairResolution pair state :=
  MarkedResidualPairResolution.prepend pair state shortening.targetPair shortening.targetState
    shortening.equivalent shortening.residualLengthEq shortening.rawBoundaryCountTailEq tail
noncomputable def resolveFuel {n : ℕ}
    {tokens : MarkedWord n}
    (fuel : ℕ)
    (pair : MarkedResidualCancellablePair tokens)
    (state : MarkedExecutionState tokens)
    (protectedNonempty :
      protectedNames tokens ≠ [])
    (hbound : pair.betweenTokens.length ≤ fuel) :
    MarkedResidualPairResolution pair state := by
  cases nextResolutionStep pair state protectedNonempty with
  | resolved resolution => exact resolution
  | shortened shortening =>
      have hfuelPositive : 0 < fuel := by
        have hshort := shortening.betweenLengthLt
        omega
      have htargetBound :
          shortening.targetPair.betweenTokens.length ≤ fuel - 1 := by
        have hshort := shortening.betweenLengthLt
        omega
      exact finishShorteningResolution shortening
        (resolveFuel (fuel - 1) shortening.targetPair shortening.targetState
          shortening.targetProtectedNonempty htargetBound)
termination_by fuel
decreasing_by
  apply Nat.sub_lt
  · exact hfuelPositive
  · omega
noncomputable def resolve {n : ℕ}
    {tokens : MarkedWord n}
    (pair : MarkedResidualCancellablePair tokens)
    (state : MarkedExecutionState tokens)
    (protectedNonempty :
      protectedNames tokens ≠ []) :
    MarkedResidualPairResolution pair state :=
  resolveFuel pair.betweenTokens.length pair state
    protectedNonempty (le_refl _)
end MarkedResidualCancellablePair
structure MarkedPairReductionResult {n : ℕ}
    {tokens : MarkedWord n}
    (state : MarkedExecutionState tokens) where
  targetEdgeCount : ℕ
  targetTokens : MarkedWord targetEdgeCount
  targetState : MarkedExecutionState targetTokens
  targetProtectedNonempty :
    protectedNames targetTokens ≠ []
  targetReduced :
    IsPairReduced (residualDarts targetTokens)
  targetResidualLengthLe :
    (residualDarts targetTokens).length ≤
      (residualDarts tokens).length
  equivalent :
    NormalizationEquivalent
      ⟨oneFace (expand tokens),
        state.valid⟩
      ⟨oneFace
        (expand targetTokens),
        targetState.valid⟩
namespace MarkedExecutionState
noncomputable def reduceResidualPairsFuel {n : ℕ}
    {tokens : MarkedWord n}
    (fuel : ℕ)
    (state : MarkedExecutionState tokens)
    (protectedNonempty :
      protectedNames tokens ≠ [])
    (hbound :
      (residualDarts tokens).length ≤ fuel) :
    MarkedPairReductionResult state := by
  by_cases hpairs :
      Nonempty
        (CancellablePair
          (residualDarts tokens))
  · cases n with
    | zero =>
        let pair := Classical.choice hpairs
        exact Fin.elim0 pair.edge
    | succ k =>
        let residualPair := Classical.choice hpairs
        let markedPair :=
          MarkedResidualCancellablePair.lift residualPair
        let resolution :=
          markedPair.resolve state protectedNonempty
        have hfuelPositive : 0 < fuel := by
          have := resolution.residualLengthLt
          omega
        have htargetBound :
            (residualDarts
                resolution.targetTokens).length ≤
              fuel - 1 := by
          have := resolution.residualLengthLt
          omega
        let tail :=
          reduceResidualPairsFuel (fuel - 1)
            resolution.targetState
            resolution.targetProtectedNonempty htargetBound
        exact
          { targetEdgeCount := tail.targetEdgeCount
            targetTokens := tail.targetTokens
            targetState := tail.targetState
            targetProtectedNonempty :=
              tail.targetProtectedNonempty
            targetReduced := tail.targetReduced
            targetResidualLengthLe := by
              have htail := tail.targetResidualLengthLe
              have hstep := resolution.residualLengthLt
              omega
            equivalent :=
              resolution.equivalent.trans tail.equivalent }
  · exact
      { targetEdgeCount := n
        targetTokens := tokens
        targetState := state
        targetProtectedNonempty := protectedNonempty
        targetReduced :=
          ⟨fun pair => hpairs ⟨pair⟩⟩
        targetResidualLengthLe := le_rfl
        equivalent := NormalizationEquivalent.refl _ }
termination_by fuel
decreasing_by
  all_goals
    exact Nat.sub_lt (by assumption) (by omega)
noncomputable def reduceResidualPairs {n : ℕ}
    {tokens : MarkedWord n}
    (state : MarkedExecutionState tokens)
    (protectedNonempty :
      protectedNames tokens ≠ []) :
    MarkedPairReductionResult state :=
  reduceResidualPairsFuel
    (residualDarts tokens).length
    state protectedNonempty (le_refl _)
end MarkedExecutionState
theorem exists_actionablePairReductionFeature_of_usedMultiplicities {n : ℕ}
    (word : SignedWord n)
    (multiplicities : HasValidUsedMultiplicities word)
    (reduced : IsPairReduced word)
    (hne : word ≠ []) :
    Nonempty (ActionablePairReductionFeature word) := by
  cases word with
  | nil =>
      exact (hne rfl).elim
  | cons d tail =>
      let a : Fin n := edgeOfDart d
      have ha : a ∈ (d :: tail).map edgeOfDart := by
        simp [a]
      let pattern :=
        Classical.choice
          (exists_edgePattern_of_multiplicity
            (d :: tail) a (multiplicities a ha))
      cases pattern with
      | boundary hcount =>
          let form :=
            Classical.choice
              (exists_boundaryOccurrenceForm (d :: tail) a hcount)
          exact ⟨.boundary a form⟩
      | positiveCrosscap hpositive hnegative =>
          let form :=
            Classical.choice
              (exists_positiveCrosscapOccurrenceForm
                (d :: tail) a hpositive hnegative)
          exact ⟨.crosscap a form⟩
      | negativeCrosscap hpositive hnegative =>
          let form :=
            Classical.choice
              (exists_negativeCrosscapOccurrenceForm
                (d :: tail) a hpositive hnegative)
          exact ⟨.crosscap a form⟩
      | opposite hpositive hnegative =>
          let form :=
            Classical.choice
              (exists_oppositeOccurrenceForm
                (d :: tail) a hpositive hnegative)
          exact ⟨form.toArc.findActionableOfUsedMultiplicities
            multiplicities reduced⟩
structure MarkedExtractionResult {n : ℕ}
    {tokens : MarkedWord n}
    (state : MarkedExecutionState tokens) where
  targetEdgeCount : ℕ
  targetTokens : MarkedWord targetEdgeCount
  targetState : MarkedExecutionState targetTokens
  targetProtectedNonempty :
    protectedNames targetTokens ≠ []
  targetResidualEmpty :
    residualDarts targetTokens = []
  equivalent :
    NormalizationEquivalent
      ⟨oneFace (expand tokens),
        state.valid⟩
      ⟨oneFace
        (expand targetTokens),
        targetState.valid⟩
namespace MarkedExecutionState
noncomputable def finishExtractionsFuel {n : ℕ}
    {tokens : MarkedWord n}
    (fuel : ℕ)
    (state : MarkedExecutionState tokens)
    (protectedNonempty :
      protectedNames tokens ≠ [])
    (reduced :
      IsPairReduced (residualDarts tokens))
    (hbound :
      (residualDarts tokens).length ≤ fuel) :
    MarkedExtractionResult state := by
  by_cases hresidual :
      residualDarts tokens = []
  · exact
      { targetEdgeCount := n
        targetTokens := tokens
        targetState := state
        targetProtectedNonempty := protectedNonempty
        targetResidualEmpty := hresidual
        equivalent := NormalizationEquivalent.refl _ }
  · let feature :=
      Classical.choice
        (exists_actionablePairReductionFeature_of_usedMultiplicities
          (residualDarts tokens)
          state.hasValidUsedMultiplicities_residualDarts
          reduced hresidual)
    let marked :=
      MarkedActionablePairReductionFeature.lift feature
    have hmarkedFeature :
        marked.residualFeature = feature := by
      dsimp [marked]
      cases feature <;> rfl
    let execution :=
      marked.extract state.separated state.classified
        state.protectedNodup state.valid
    let extractedState :
        MarkedExecutionState marked.targetTokens :=
      { valid := execution.targetValid
        separated := execution.targetSeparated
        classified := execution.targetClassified
        protectedNodup :=
          execution.targetProtectedNodup }
    have extractedProtectedNonempty :
        protectedNames
            marked.targetTokens ≠ [] :=
      marked.protectedNames_targetTokens_ne_nil
    let reduction :=
      extractedState.reduceResidualPairs
        extractedProtectedNonempty
    have hextractionShort :
        (residualDarts
            marked.targetTokens).length <
          (residualDarts tokens).length := by
      rw [marked.residualDarts_targetTokens, hmarkedFeature]
      exact feature.residualWord_length_lt
    have hnextShort :
        (residualDarts
            reduction.targetTokens).length <
          (residualDarts tokens).length :=
      reduction.targetResidualLengthLe.trans_lt
        hextractionShort
    have hfuelPositive : 0 < fuel := by
      omega
    have htargetBound :
        (residualDarts
            reduction.targetTokens).length ≤
          fuel - 1 := by
      omega
    let tail :=
      finishExtractionsFuel (fuel - 1)
        reduction.targetState
        reduction.targetProtectedNonempty
        reduction.targetReduced htargetBound
    exact
      { targetEdgeCount := tail.targetEdgeCount
        targetTokens := tail.targetTokens
        targetState := tail.targetState
        targetProtectedNonempty :=
          tail.targetProtectedNonempty
        targetResidualEmpty := tail.targetResidualEmpty
        equivalent :=
          execution.equivalent.trans
            (reduction.equivalent.trans tail.equivalent) }
termination_by fuel
decreasing_by
  exact Nat.sub_lt hfuelPositive (by omega)
noncomputable def finishExtractions {n : ℕ}
    {tokens : MarkedWord n}
    (state : MarkedExecutionState tokens)
    (protectedNonempty :
      protectedNames tokens ≠ [])
    (reduced :
      IsPairReduced (residualDarts tokens)) :
    MarkedExtractionResult state :=
  finishExtractionsFuel
    (residualDarts tokens).length
    state protectedNonempty reduced (le_refl _)
noncomputable def normalizePairReducedMarked {n : ℕ}
    (word : SignedWord n)
    (valid : (oneFace word).IsSurfaceValid)
    (reduced : IsPairReduced word) :
    MarkedExtractionResult
      (MarkedExecutionState.ofWord word valid) := by
  let initialState :=
    MarkedExecutionState.ofWord word valid
  have hword : word ≠ [] := by
    simpa only [oneFace_boundary] using
      valid.2.1 (0 : (oneFace word).Face)
  have initialReduced :
      IsPairReduced
        (residualDarts
          (ReductionToken.ofWord word)) := by
    simpa using reduced
  have initialResidualNonempty :
      residualDarts
          (ReductionToken.ofWord word) ≠ [] := by
    simpa using hword
  let feature :=
    Classical.choice
      (exists_actionablePairReductionFeature_of_usedMultiplicities
        (residualDarts
          (ReductionToken.ofWord word))
        initialState.hasValidUsedMultiplicities_residualDarts
        initialReduced initialResidualNonempty)
  let marked :=
    MarkedActionablePairReductionFeature.lift feature
  let execution :=
    marked.extract initialState.separated
      initialState.classified initialState.protectedNodup
      initialState.valid
  let extractedState :
      MarkedExecutionState marked.targetTokens :=
    { valid := execution.targetValid
      separated := execution.targetSeparated
      classified := execution.targetClassified
      protectedNodup :=
        execution.targetProtectedNodup }
  let reduction :=
    extractedState.reduceResidualPairs
      marked.protectedNames_targetTokens_ne_nil
  let tail :=
    reduction.targetState.finishExtractions
      reduction.targetProtectedNonempty
      reduction.targetReduced
  exact
    { targetEdgeCount := tail.targetEdgeCount
      targetTokens := tail.targetTokens
      targetState := tail.targetState
      targetProtectedNonempty :=
        tail.targetProtectedNonempty
      targetResidualEmpty := tail.targetResidualEmpty
      equivalent :=
        execution.equivalent.trans
          (reduction.equivalent.trans tail.equivalent) }
end MarkedExecutionState
structure TerminalProtectedWord where
  edgeCount : ℕ
  atoms : List (ProtectedAtom edgeCount)
  atomsNonempty : atoms ≠ []
  namesNodup : (ProtectedAtom.sequenceNames atoms).Nodup
  valid :
    (oneFace
      (ProtectedAtom.sequenceWord atoms)).IsSurfaceValid
namespace TerminalProtectedWord
def validPresentation (terminal : TerminalProtectedWord) :
    ValidPresentation :=
  ⟨oneFace
      (ProtectedAtom.sequenceWord terminal.atoms),
    terminal.valid⟩
end TerminalProtectedWord
namespace MarkedExecutionState
noncomputable def toTerminalProtectedWord {n : ℕ}
    {tokens : MarkedWord n}
    (state : MarkedExecutionState tokens)
    (protectedNonempty :
      protectedNames tokens ≠ [])
    (residualEmpty :
      residualDarts tokens = []) :
    TerminalProtectedWord where
  edgeCount := n
  atoms :=
    terminalAtoms tokens state.classified
      residualEmpty
  atomsNonempty :=
    terminalAtoms_ne_nil_of_protectedNames_ne_nil
      tokens state.classified residualEmpty protectedNonempty
  namesNodup := by
    rw [← protectedNames_map_ofProtectedAtom,
      ← eq_map_terminalAtoms
        tokens state.classified residualEmpty]
    exact state.protectedNodup
  valid := by
    simpa only [
      expand_eq_sequenceWord_terminalAtoms
        tokens state.classified residualEmpty] using
      state.valid
theorem expand_eq_toTerminalProtectedWord_sequenceWord {n : ℕ}
    {tokens : MarkedWord n}
    (state : MarkedExecutionState tokens)
    (protectedNonempty :
      protectedNames tokens ≠ [])
    (residualEmpty :
      residualDarts tokens = []) :
    expand tokens =
      ProtectedAtom.sequenceWord
        (state.toTerminalProtectedWord
          protectedNonempty residualEmpty).atoms :=
  expand_eq_sequenceWord_terminalAtoms
    tokens state.classified residualEmpty
end MarkedExecutionState
namespace TerminalCompletedWord
end TerminalCompletedWord
namespace TerminalProtectedWord
end TerminalProtectedWord
namespace TerminalCompletedNormalizer
end TerminalCompletedNormalizer
namespace TerminalProtectedNormalizer
end TerminalProtectedNormalizer
end Pairing
end WordReduction
end FiniteCyclicPresentation
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ValidWord -/
section
open LeanEval.Topology.ClassificationOfSurfaces
open FiniteCyclicPresentation
open SurfaceCellComplex (SignedDart)
namespace SurfaceWordAlphabet
def asDart {n : ℕ} (a : Fin n × Bool) : SignedDart (Fin n) :=
  if a.2 then .neg a.1 else .pos a.1
end SurfaceWordAlphabet
end

/- RawBridge -/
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
theorem code_read {n : ℕ} (u : L n) : code (SurfaceWordAlphabet.asDart u) = u := by
  rcases u with ⟨e,b⟩; cases b <;> rfl
theorem read_code {n : ℕ} (d : SignedDart (Fin n)) : SurfaceWordAlphabet.asDart (code d) = d := by cases d <;> rfl
def good (F : Family) := F.2 ≠ [] ∧ [] ∉ F.2 ∧
    (∀ i j : Fin F.2.length, (F.2.get i).IsRotated (F.2.get j) → i = j) ∧
    (∀ a : Fin F.1, let c := (F.2.flatten.map Prod.fst).count a; c = 1 ∨ c = 2)
theorem count_faces {n : ℕ} (ws : List (SignedWord n)) (a : Fin n) :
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

/- IsoBridge -/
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
theorem orient_code {n : ℕ} (b : Bool) (v : SignedWord n) :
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

/- EdgeBridge -/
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
theorem expand_code {n : ℕ} (e : Fin n) (w : SignedWord n) :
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

/- CutBridge -/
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
theorem retain_code {n : ℕ} (w : SignedWord n) :
  (P2.retainWord w).map code = retain (w.map code) := by
  simp [retain,P2.retainWord,List.map_map,Function.comp_def,code_cast]
theorem stored_code {n : ℕ} (r : Bool) (w : SignedWord n) :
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

/- ChainBridge -/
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

/- CancelPure -/
section
open LeanEval.Topology.ClassificationOfSurfaces FiniteCyclicPresentation WordReduction WordReduction.Pairing
open SurfaceCellComplex (SignedDart)
namespace PoincareRawPolygon
noncomputable section
def reduced (Y : Family) := ∃ u, Y.2=[u] ∧ ∀ (a : Fin Y.1) (b : Bool) s, ¬u.IsRotated ((a,b)::(a,!b)::s)
theorem mapped_dart {n : ℕ} (a : Fin n) (b : Bool) : code (dart a b) = (a,b) := by cases b <;> rfl
theorem decoded_dart {n : ℕ} (a : Fin n) (b : Bool) : SurfaceWordAlphabet.asDart (a,b) = dart a b := by cases b <;> rfl
theorem inverseWordPair {n : ℕ} (a : Fin n) (b : Bool) : inversePair a b = [dart a b,dart a (!b)] := by cases b <;> rfl
theorem reduced_iff {n : ℕ} (w : SignedWord n) :
  reduced (raw (Dyck.oneFace w)) ↔ IsPairReduced w := by
  constructor
  · rintro ⟨u,hu,nor⟩
    change [w.map code]=[u] at hu
    obtain rfl := List.cons.inj hu |>.1
    refine ⟨fun p => ?_⟩
    apply nor p.edge p.negativeFirst (p.tail.map code)
    exact (by simpa [inverseWordPair,List.map_append,mapped_dart] using p.rotated.map code)
  · intro red
    refine ⟨w.map code,rfl,?_⟩
    intro a b s rot
    apply red.false
    refine ⟨a,s.map SurfaceWordAlphabet.asDart,b,?_⟩
    simpa [inverseWordPair,List.map_map,Function.comp_def,read_code,decoded_dart] using rot.map SurfaceWordAlphabet.asDart
end
end PoincareRawPolygon
end

/- Blocks -/
section
open LeanEval.Topology.ClassificationOfSurfaces FiniteCyclicPresentation WordReduction WordReduction.Pairing
open SurfaceCellComplex (SignedDart)
namespace PoincareRawPolygon
noncomputable section
def spine {n : ℕ} (v : List (L n)) := (v.take ((v.length+1)/2)).map Prod.fst
def completeShape {n : ℕ} (v : List (L n)) := ∃ a b : L n,
  v=[a,a] ∨ v=[a,b,(a.1,!a.2)] ∨ v=[(a.1,false),(b.1,false),(a.1,true),(b.1,true)]
def shape {n : ℕ} (done : Bool) (v : List (L n)) := (done=false ∧ v.length=1) ∨ completeShape v
def blocks (done : Bool) (X : Family) := ∃ t : List (List (L X.1)), X.2=[t.flatten] ∧
    (t.flatMap spine).Nodup ∧ ∀ v ∈ t, shape done v
def encodeBlock {n} (b : CompletedBlock n) := b.word.map code
def encodeAtom {n} (b : ProtectedAtom n) := b.word.map code
theorem spine_block {n} (b : CompletedBlock n) : spine (encodeBlock b)=b.names := by
  cases b with
  | crosscap a s => cases s <;> norm_num [spine,encodeBlock,CompletedBlock.word,CompletedBlock.names,dart,code]
  | handle a b => norm_num [spine,encodeBlock,CompletedBlock.word,CompletedBlock.names,code]
  | boundary a b s t => cases s <;> cases t <;> norm_num [spine,encodeBlock,CompletedBlock.word,CompletedBlock.names,boundaryLoopWord,dart,code]
theorem spine_atom {n} (b : ProtectedAtom n) : spine (encodeAtom b)=b.names := by
  cases b with
  | boundary a s => cases s <;> norm_num [spine,encodeAtom,ProtectedAtom.word,ProtectedAtom.names,dart,code]
  | completed b => exact spine_block b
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
theorem atom_iff {n} (v : List (L n)) : shape false v ↔ ∃ b : ProtectedAtom n, encodeAtom b=v := by
  constructor
  · rintro (⟨_,single⟩|h)
    · obtain ⟨⟨a,s⟩,rfl⟩ := List.length_eq_one_iff.mp single
      exact ⟨.boundary a s,by cases s <;> rfl⟩
    · obtain ⟨b,rfl⟩ := (complete_iff _).mp h
      exact ⟨.completed b,rfl⟩
  · rintro ⟨b,rfl⟩
    cases b with
    | boundary a s => exact Or.inl ⟨rfl,by cases s <;> rfl⟩
    | completed b => exact Or.inr ((complete_iff _).mpr ⟨b,rfl⟩)
theorem atom_words {n} (as : List (ProtectedAtom n)) :
  (ProtectedAtom.sequenceWord as).map code = (as.map encodeAtom).flatten := by
  induction as with
  | nil => rfl
  | cons a as ih => simpa [ProtectedAtom.sequenceWord, List.map_append,encodeAtom] using congrArg (fun l => encodeAtom a ++ l) ih
theorem atom_names {n} (as : List (ProtectedAtom n)) :
  (as.map encodeAtom).flatMap spine = ProtectedAtom.sequenceNames as := by
  simp [ProtectedAtom.sequenceNames,List.flatMap_def,List.map_map,Function.comp_def,spine_atom]
theorem protected_shape (t : TerminalProtectedWord) : blocks false (raw t.validPresentation.presentation) := by
  refine ⟨t.atoms.map encodeAtom,?_,?_,?_⟩
  · exact congrArg (fun l => [l]) (atom_words t.atoms)
  · exact (atom_names _).symm ▸ t.namesNodup
  · intro v hv
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
    exact (atom_iff _).mpr ⟨b,rfl⟩
end
end PoincareRawPolygon
end

/- ExtractPure -/
section
open LeanEval.Topology.ClassificationOfSurfaces FiniteCyclicPresentation WordReduction WordReduction.Pairing
namespace PoincareRawPolygon
noncomputable section
theorem extract (X : Family) (vx : good X) (red : reduced X) :
    ∃ Y, good Y ∧ blocks false Y ∧ reachable X Y := by
  rcases X with ⟨n,faces⟩
  obtain ⟨u,hu,hrr⟩ := red
  change faces=[u] at hu
  change List (L n) at u
  let w := u.map SurfaceWordAlphabet.asDart
  have eq : raw (Dyck.oneFace w) = ⟨n,faces⟩ := by
    change (⟨n,[w.map code]⟩ : Family)=_
    rw [hu]
    simp [w,List.map_map,Function.comp_def,code_read]
  have red0 : reduced ⟨n,faces⟩ := ⟨u,hu,hrr⟩
  rw [←eq] at red0 vx ⊢
  let v := valid_of_good _ vx
  let rr := (reduced_iff w).mp red0
  let ex := MarkedExecutionState.normalizePairReducedMarked w v rr
  let t := ex.targetState.toTerminalProtectedWord ex.targetProtectedNonempty ex.targetResidualEmpty
  have tEq : (⟨Dyck.oneFace (ReductionToken.expand ex.targetTokens),ex.targetState.valid⟩ : ValidPresentation)=
      t.validPresentation := by
    apply ValidPresentation.ext
    exact congrArg Dyck.oneFace (ex.targetState.expand_eq_toTerminalProtectedWord_sequenceWord ex.targetProtectedNonempty ex.targetResidualEmpty)
  have he : NormalizationEquivalent ⟨Dyck.oneFace w,v⟩ ⟨Dyck.oneFace (ReductionToken.expand ex.targetTokens),ex.targetState.valid⟩ := by simpa using ex.equivalent
  rw [tEq] at he
  exact ⟨_,good_of_valid _ t.valid,protected_shape t,from_chain he⟩
end
end PoincareRawPolygon
end

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R2_H1_R1.H2 :=
  PoincareRawPolygon.extract
