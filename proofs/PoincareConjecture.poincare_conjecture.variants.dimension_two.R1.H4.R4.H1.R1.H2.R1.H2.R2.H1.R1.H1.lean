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
end SignedDart
end SurfaceCellComplex
namespace FiniteSurfaceTriangulation
variable {S : Type*} [TopologicalSpace S]
end FiniteSurfaceTriangulation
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
end OrientedFace
def orientedBoundary (P : FiniteCyclicPresentation)
    (f : P.OrientedFace) : List P.Dart :=
  if f.orientation then inverseWord (P.boundary f.face) else P.boundary f.face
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
def retainWord {n : ℕ} (word : List (SignedDart (Fin n))) :
    List (SignedDart (Fin (n + 1))) :=
  word.map P1.castSuccDart
def storedWord {α : Type*} (orientation : Bool)
    (word : List (SignedDart α)) : List (SignedDart α) :=
  if orientation then inverseWord word else word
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
abbrev oneFace {n : ℕ} (word : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation where
  edgeCount := n
  faces := [word]
theorem oneFace_boundary_zero {n : ℕ} (word : List (SignedDart (Fin n))) :
    (oneFace word).boundary 0 = word :=
  rfl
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
end Dyck
namespace Crosscap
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
end Dyck
namespace Crosscap
end Crosscap
namespace Handle
end Handle
namespace HandleToCrosscaps
end HandleToCrosscaps
namespace LoopGrouping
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
abbrev target {n : ℕ} (X : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation :=
  Dyck.oneFace X
abbrev source {n : ℕ} (X : List (SignedDart (Fin n))) :
    FiniteCyclicPresentation :=
  Dyck.oneFace
    ([.pos (P1.freshEdge n), .neg (P1.freshEdge n)] ++
      P2.retainWord X)
theorem retainWord_contractWord_of_fresh_not_mem {n : ℕ}
    (word : List (SignedDart (Fin (n + 1))))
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
    (X : List (SignedDart (Fin (n + 1)))) :
    List (SignedDart (Fin (n + 1))) :=
  X.map (SignedDart.mapEquiv (moveToLast a))
def lowerTail {n : ℕ} (a : Fin (n + 1))
    (X : List (SignedDart (Fin (n + 1)))) :
    List (SignedDart (Fin n)) :=
  P1.contractWord (renamedTail a X)
theorem freshEdge_not_mem_renamedTail {n : ℕ}
    (a : Fin (n + 1))
    (X : List (SignedDart (Fin (n + 1))))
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
    (X : List (SignedDart (Fin (n + 1))))
    (ha : a ∉ X.map edgeOfDart) :
    P2.retainWord (lowerTail a X) = renamedTail a X :=
  retainWord_contractWord_of_fresh_not_mem
    (renamedTail a X) (freshEdge_not_mem_renamedTail a X ha)
abbrev namedSource {n : ℕ} (a : Fin (n + 1))
    (X : List (SignedDart (Fin (n + 1)))) :
    FiniteCyclicPresentation :=
  Dyck.oneFace ([.pos a, .neg a] ++ X)
def namedSourceSignedIso {n : ℕ}
    (a : Fin (n + 1))
    (X : List (SignedDart (Fin (n + 1))))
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
def sourceCut {n : ℕ} (X : List (SignedDart (Fin n))) :
    P2Cut (source X) where
  face := ⟨0, false⟩
  left := [.pos (P1.freshEdge n)]
  right := [.neg (P1.freshEdge n)] ++ P2.retainWord X
  boundary_rotated := by
    exact List.IsRotated.refl _
def targetCut {n : ℕ} (X : List (SignedDart (Fin n))) :
    P2Cut (target X) :=
  P2Cut.canonical ⟨0, false⟩ 0
@[simp]
theorem sourceCut_left {n : ℕ} (X : List (SignedDart (Fin n))) :
    (sourceCut X).left = [.pos (P1.freshEdge n)] :=
  rfl
@[simp]
theorem sourceCut_right {n : ℕ} (X : List (SignedDart (Fin n))) :
    (sourceCut X).right =
      [.neg (P1.freshEdge n)] ++ P2.retainWord X :=
  rfl
theorem sourceCut_isNondegenerate {n : ℕ}
    (X : List (SignedDart (Fin n))) :
    (sourceCut X).IsNondegenerate := by
  constructor <;> simp
@[simp]
theorem targetCut_left {n : ℕ} (X : List (SignedDart (Fin n))) :
    (targetCut X).left = [] :=
  rfl
theorem expandWord_retainWord_fresh {n : ℕ}
    (X : List (SignedDart (Fin n))) :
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
    (X : List (SignedDart (Fin n))) :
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
    (X : List (SignedDart (Fin n)))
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
    (X : List (SignedDart (Fin n)))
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
theorem sphereNormalizationEquivalent
    (validSource : (source ([] : List (SignedDart (Fin 0)))).IsSurfaceValid) :
    NormalizationEquivalent
      ⟨source ([] : List (SignedDart (Fin 0))), validSource⟩
      ⟨twoMonogonSphere, twoMonogonSphere_isSurfaceValid⟩ := by
  let X : List (SignedDart (Fin 0)) := []
  let sourceSplit := P2.split (source X) (sourceCut X)
  let targetSplit := P2.split (target X) (targetCut X)
  let validSourceSplit : sourceSplit.IsSurfaceValid :=
    P2.split_isSurfaceValid (source X) (sourceCut X) validSource
  have htargetSplit : targetSplit = twoMonogonSphere := by
    rfl
  let validTargetSplit : targetSplit.IsSurfaceValid :=
    htargetSplit.symm ▸ twoMonogonSphere_isSurfaceValid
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
  have htargetNode :
      (⟨targetSplit, validTargetSplit⟩ : ValidPresentation) =
        ⟨twoMonogonSphere, twoMonogonSphere_isSurfaceValid⟩ := by
    apply ValidPresentation.ext
    exact htargetSplit
  rw [← htargetNode]
  exact hsource.trans hmiddle
namespace Context
end Context
abbrev negativeNamedSource {n : ℕ} (a : Fin (n + 1))
    (X : List (SignedDart (Fin (n + 1)))) :
    FiniteCyclicPresentation :=
  Dyck.oneFace ([.neg a, .pos a] ++ X)
def negativeNamedSourceSignedIso {n : ℕ}
    (a : Fin (n + 1))
    (X : List (SignedDart (Fin (n + 1))))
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
def inversePair {Edge : Type} (a : Edge) : Bool → List (SignedDart Edge)
  | false => [.pos a, .neg a]
  | true => [.neg a, .pos a]
structure CancellablePair {n : ℕ}
    (word : List (SignedDart (Fin n))) where
  edge : Fin n
  tail : List (SignedDart (Fin n))
  negativeFirst : Bool
  rotated : word.IsRotated (inversePair edge negativeFirst ++ tail)
def IsPairReduced {n : ℕ}
    (word : List (SignedDart (Fin n))) : Prop :=
  IsEmpty (CancellablePair word)
theorem CancellablePair.edge_not_mem_tail {n : ℕ}
    {word : List (SignedDart (Fin n))}
    (pair : CancellablePair word)
    (valid : (Dyck.oneFace word).IsSurfaceValid) :
    pair.edge ∉ pair.tail.map edgeOfDart := by
  intro htail
  have hpositive :
      0 < (pair.tail.map edgeOfDart).count pair.edge :=
    List.count_pos_iff.mpr htail
  have hcount :=
    (pair.rotated.map edgeOfDart).perm.count_eq pair.edge
  have hmultiplicity := valid.2.2.2 pair.edge
  rw [Dyck.oneFace_edgeMultiplicity] at hmultiplicity
  have hcount' :
      (word.map edgeOfDart).count pair.edge =
        2 + (pair.tail.map edgeOfDart).count pair.edge := by
    rw [hcount]
    cases pair.negativeFirst <;>
      simp [inversePair, edgeOfDart] <;>
      omega
  omega
theorem predecessor_eq_zero_of_lowerTail_eq_nil {n : ℕ}
    (a : Fin (n + 1))
    (X : List (SignedDart (Fin (n + 1))))
    (ha : a ∉ X.map edgeOfDart)
    (hlower : Cancellation.lowerTail a X = [])
    (valid : (Cancellation.namedSource a X).IsSurfaceValid) :
    n = 0 := by
  have hrenamed :
      Cancellation.renamedTail a X = [] := by
    rw [← Cancellation.retainWord_lowerTail a X ha, hlower]
    rfl
  have hX : X = [] := by
    simpa [Cancellation.renamedTail] using hrenamed
  by_contra hn
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  let e : Fin n := ⟨0, hnpos⟩
  let b : Fin (n + 1) :=
    (Cancellation.moveToLast a).symm e.castSucc
  have hba : b ≠ a := by
    intro h
    have hmapped := congrArg (Cancellation.moveToLast a) h
    have hbmap :
        Cancellation.moveToLast a b = e.castSucc := by
      exact (Cancellation.moveToLast a).apply_symm_apply e.castSucc
    rw [hbmap] at hmapped
    rw [show Cancellation.moveToLast a a = Fin.last n by
      simp [Cancellation.moveToLast]]
      at hmapped
    exact Fin.castSucc_ne_last e hmapped
  have hmultiplicity := valid.2.2.2 b
  rw [Dyck.oneFace_edgeMultiplicity] at hmultiplicity
  simp [hX, edgeOfDart, hba.symm] at hmultiplicity
structure ReducedWordResult (P : ValidPresentation) where
  edgeCount : ℕ
  word : List (SignedDart (Fin edgeCount))
  valid : (Dyck.oneFace word).IsSurfaceValid
  reduced : IsPairReduced word
  equivalent :
    NormalizationEquivalent P ⟨Dyck.oneFace word, valid⟩
inductive CancellationResult (P : ValidPresentation)
  | sphere
      (equivalent :
        NormalizationEquivalent P
          ⟨twoMonogonSphere, twoMonogonSphere_isSurfaceValid⟩)
  | reduced (result : ReducedWordResult P)
namespace CancellationResult
noncomputable def ofEquivalent {P Q : ValidPresentation}
    (hPQ : NormalizationEquivalent P Q) :
    CancellationResult Q → CancellationResult P
  | .sphere hQS => .sphere (hPQ.trans hQS)
  | .reduced result =>
      .reduced
        { edgeCount := result.edgeCount
          word := result.word
          valid := result.valid
          reduced := result.reduced
          equivalent := hPQ.trans result.equivalent }
end CancellationResult
private noncomputable def cancellationResult_sphere_of_lowerTail_eq_nil {n : ℕ}
    {word : List (SignedDart (Fin (n + 1)))} (pair : CancellablePair word)
    (ha : pair.edge ∉ pair.tail.map edgeOfDart)
    (hlower : Cancellation.lowerTail pair.edge pair.tail = [])
    (valid : (Dyck.oneFace word).IsSurfaceValid) :
    CancellationResult ⟨Dyck.oneFace word, valid⟩ := by
  let a := pair.edge
  let X := pair.tail
  cases horientation : pair.negativeFirst
  · have hrotated : word.IsRotated ([.pos a, .neg a] ++ X) := by
      simpa [a, X, inversePair, horientation] using pair.rotated
    let rotation := Dyck.oneFaceSignedIsoOfIsRotated hrotated
    let validNamed : (Cancellation.namedSource a X).IsSurfaceValid :=
      rotation.isSurfaceValid valid
    have hnzero := predecessor_eq_zero_of_lowerTail_eq_nil a X ha hlower validNamed
    subst n
    let renameIso := Cancellation.namedSourceSignedIso a X ha
    let validBase : (Cancellation.source (Cancellation.lowerTail a X)).IsSurfaceValid :=
      renameIso.isSurfaceValid validNamed
    have hRotate : NormalizationEquivalent
        ⟨Dyck.oneFace word, valid⟩ ⟨Cancellation.namedSource a X, validNamed⟩ :=
      NormalizationEquivalent.ofSignedIso rotation
    have hRename : NormalizationEquivalent
        ⟨Cancellation.namedSource a X, validNamed⟩
        ⟨Cancellation.source (Cancellation.lowerTail a X), validBase⟩ :=
      NormalizationEquivalent.ofSignedIso renameIso
    have hToBase : NormalizationEquivalent
        ⟨Dyck.oneFace word, valid⟩
        ⟨Cancellation.source (Cancellation.lowerTail a X), validBase⟩ :=
      hRotate.trans hRename
    have hbase : Cancellation.source (Cancellation.lowerTail a X) =
        Cancellation.source ([] : List (SignedDart (Fin 0))) :=
      congrArg Cancellation.source hlower
    let validEmpty :
        (Cancellation.source ([] : List (SignedDart (Fin 0)))).IsSurfaceValid :=
      hbase ▸ validBase
    have hnode :
        (⟨Cancellation.source (Cancellation.lowerTail a X), validBase⟩ :
            ValidPresentation) =
          ⟨Cancellation.source ([] : List (SignedDart (Fin 0))), validEmpty⟩ :=
      ValidPresentation.ext hbase
    rw [hnode] at hToBase
    exact .sphere
      (hToBase.trans (Cancellation.sphereNormalizationEquivalent validEmpty))
  · have hrotated : word.IsRotated ([.neg a, .pos a] ++ X) := by
      simpa [a, X, inversePair, horientation] using pair.rotated
    let rotation := Dyck.oneFaceSignedIsoOfIsRotated hrotated
    let validNegative : (Cancellation.negativeNamedSource a X).IsSurfaceValid :=
      rotation.isSurfaceValid valid
    let signIso := Cancellation.negativeNamedSourceSignedIso a X ha
    let validNamed : (Cancellation.namedSource a X).IsSurfaceValid :=
      signIso.isSurfaceValid validNegative
    have hnzero := predecessor_eq_zero_of_lowerTail_eq_nil a X ha hlower validNamed
    subst n
    let renameIso := Cancellation.namedSourceSignedIso a X ha
    let validBase : (Cancellation.source (Cancellation.lowerTail a X)).IsSurfaceValid :=
      renameIso.isSurfaceValid validNamed
    have hRotate : NormalizationEquivalent
        ⟨Dyck.oneFace word, valid⟩
        ⟨Cancellation.negativeNamedSource a X, validNegative⟩ :=
      NormalizationEquivalent.ofSignedIso rotation
    have hSign : NormalizationEquivalent
        ⟨Cancellation.negativeNamedSource a X, validNegative⟩
        ⟨Cancellation.namedSource a X, validNamed⟩ :=
      NormalizationEquivalent.ofSignedIso signIso
    have hRename : NormalizationEquivalent
        ⟨Cancellation.namedSource a X, validNamed⟩
        ⟨Cancellation.source (Cancellation.lowerTail a X), validBase⟩ :=
      NormalizationEquivalent.ofSignedIso renameIso
    have hToBase : NormalizationEquivalent
        ⟨Dyck.oneFace word, valid⟩
        ⟨Cancellation.source (Cancellation.lowerTail a X), validBase⟩ :=
      hRotate.trans (hSign.trans hRename)
    have hbase : Cancellation.source (Cancellation.lowerTail a X) =
        Cancellation.source ([] : List (SignedDart (Fin 0))) :=
      congrArg Cancellation.source hlower
    let validEmpty :
        (Cancellation.source ([] : List (SignedDart (Fin 0)))).IsSurfaceValid :=
      hbase ▸ validBase
    have hnode :
        (⟨Cancellation.source (Cancellation.lowerTail a X), validBase⟩ :
            ValidPresentation) =
          ⟨Cancellation.source ([] : List (SignedDart (Fin 0))), validEmpty⟩ :=
      ValidPresentation.ext hbase
    rw [hnode] at hToBase
    exact .sphere
      (hToBase.trans (Cancellation.sphereNormalizationEquivalent validEmpty))
private theorem exists_cancellationStep_of_lowerTail_ne_nil {n : ℕ}
    {word : List (SignedDart (Fin (n + 1)))} (pair : CancellablePair word)
    (ha : pair.edge ∉ pair.tail.map edgeOfDart)
    (hlower : Cancellation.lowerTail pair.edge pair.tail ≠ [])
    (valid : (Dyck.oneFace word).IsSurfaceValid) :
    ∃ validLower :
        (Cancellation.target
          (Cancellation.lowerTail pair.edge pair.tail)).IsSurfaceValid,
      NormalizationEquivalent ⟨Dyck.oneFace word, valid⟩
        ⟨Cancellation.target (Cancellation.lowerTail pair.edge pair.tail), validLower⟩ := by
  let a := pair.edge
  let X := pair.tail
  let lower := Cancellation.lowerTail a X
  cases horientation : pair.negativeFirst
  · have hrotated : word.IsRotated ([.pos a, .neg a] ++ X) := by
      simpa [a, X, inversePair, horientation] using pair.rotated
    let rotation := Dyck.oneFaceSignedIsoOfIsRotated hrotated
    let validNamed : (Cancellation.namedSource a X).IsSurfaceValid :=
      rotation.isSurfaceValid valid
    let renameIso := Cancellation.namedSourceSignedIso a X ha
    let validBase : (Cancellation.source lower).IsSurfaceValid :=
      renameIso.isSurfaceValid validNamed
    let validLower : (Cancellation.target lower).IsSurfaceValid :=
      Cancellation.target_isSurfaceValid lower hlower validBase
    have hRotate : NormalizationEquivalent
        ⟨Dyck.oneFace word, valid⟩ ⟨Cancellation.namedSource a X, validNamed⟩ :=
      NormalizationEquivalent.ofSignedIso rotation
    have hRename : NormalizationEquivalent
        ⟨Cancellation.namedSource a X, validNamed⟩
        ⟨Cancellation.source lower, validBase⟩ :=
      NormalizationEquivalent.ofSignedIso renameIso
    refine ⟨validLower, ?_⟩
    exact hRotate.trans
      (hRename.trans
        (Cancellation.normalizationEquivalent lower hlower validBase))
  · have hrotated : word.IsRotated ([.neg a, .pos a] ++ X) := by
      simpa [a, X, inversePair, horientation] using pair.rotated
    let rotation := Dyck.oneFaceSignedIsoOfIsRotated hrotated
    let validNegative : (Cancellation.negativeNamedSource a X).IsSurfaceValid :=
      rotation.isSurfaceValid valid
    let signIso := Cancellation.negativeNamedSourceSignedIso a X ha
    let validNamed : (Cancellation.namedSource a X).IsSurfaceValid :=
      signIso.isSurfaceValid validNegative
    let renameIso := Cancellation.namedSourceSignedIso a X ha
    let validBase : (Cancellation.source lower).IsSurfaceValid :=
      renameIso.isSurfaceValid validNamed
    let validLower : (Cancellation.target lower).IsSurfaceValid :=
      Cancellation.target_isSurfaceValid lower hlower validBase
    have hRotate : NormalizationEquivalent
        ⟨Dyck.oneFace word, valid⟩
        ⟨Cancellation.negativeNamedSource a X, validNegative⟩ :=
      NormalizationEquivalent.ofSignedIso rotation
    have hSign : NormalizationEquivalent
        ⟨Cancellation.negativeNamedSource a X, validNegative⟩
        ⟨Cancellation.namedSource a X, validNamed⟩ :=
      NormalizationEquivalent.ofSignedIso signIso
    have hRename : NormalizationEquivalent
        ⟨Cancellation.namedSource a X, validNamed⟩
        ⟨Cancellation.source lower, validBase⟩ :=
      NormalizationEquivalent.ofSignedIso renameIso
    refine ⟨validLower, ?_⟩
    exact hRotate.trans
      (hSign.trans
        (hRename.trans
          (Cancellation.normalizationEquivalent lower hlower validBase)))
noncomputable def cancelInversePairsFuel (fuel : ℕ) {n : ℕ}
    (word : List (SignedDart (Fin n)))
    (valid : (Dyck.oneFace word).IsSurfaceValid) :
    word.length ≤ fuel →
      CancellationResult ⟨Dyck.oneFace word, valid⟩ := by
  classical
  intro hbound
  by_cases hpairs : Nonempty (CancellablePair word)
  · let pair := Classical.choice hpairs
    cases n with
    | zero =>
        exact Fin.elim0 pair.edge
    | succ n =>
        let a : Fin (n + 1) := pair.edge
        let X : List (SignedDart (Fin (n + 1))) := pair.tail
        have ha : a ∉ X.map edgeOfDart :=
          pair.edge_not_mem_tail valid
        let lower := Cancellation.lowerTail a X
        have hlowerLength : lower.length = X.length := by
          have hlength :=
            congrArg List.length
              (Cancellation.retainWord_lowerTail a X ha)
          simpa [lower, P2.retainWord,
            Cancellation.renamedTail] using hlength
        have hwordLength :
            word.length = 2 + X.length := by
          have hlength := pair.rotated.perm.length_eq
          cases horientation : pair.negativeFirst
          · have hlength' :
                word.length = X.length + 1 + 1 := by
              simpa [a, X, inversePair, horientation] using hlength
            omega
          · have hlength' :
                word.length = X.length + 1 + 1 := by
              simpa [a, X, inversePair, horientation] using hlength
            omega
        have hlowerShorter : lower.length < word.length := by
          omega
        have hfuelPositive : 0 < fuel := by
          omega
        have hlowerBound : lower.length ≤ fuel - 1 := by
          omega
        by_cases hlower : lower = []
        · exact cancellationResult_sphere_of_lowerTail_eq_nil pair ha hlower valid
        · let stepWitness :=
            exists_cancellationStep_of_lowerTail_ne_nil pair ha hlower valid
          let validLower := Classical.choose stepWitness
          have hstep := Classical.choose_spec stepWitness
          exact (cancelInversePairsFuel (fuel - 1) lower validLower hlowerBound).ofEquivalent hstep
  · exact .reduced
      { edgeCount := n
        word := word
        valid := valid
        reduced := ⟨fun pair ↦ hpairs ⟨pair⟩⟩
        equivalent := NormalizationEquivalent.refl _ }
termination_by fuel
decreasing_by
  all_goals
    apply Nat.sub_lt
    · exact hfuelPositive
    · omega
noncomputable def cancelInversePairs {n : ℕ}
    (word : List (SignedDart (Fin n)))
    (valid : (Dyck.oneFace word).IsSurfaceValid) :
    CancellationResult ⟨Dyck.oneFace word, valid⟩ :=
  cancelInversePairsFuel word.length word valid (le_refl _)
namespace Pairing
def dart {α : Type*} (a : α) : Bool → SignedDart α
  | false => .pos a
  | true => .neg a
namespace ResidualPairReductionTrace
end ResidualPairReductionTrace
namespace ResidualPairReduction
end ResidualPairReduction
namespace ActionablePairReductionFeature
end ActionablePairReductionFeature
namespace ExtractedBlock
end ExtractedBlock
namespace CompletedBlock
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
theorem reduced_iff {n : ℕ} (w : List (SignedDart (Fin n))) :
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
theorem cancel (X : Family) (vx : good X) (hs : X.2.length=1) :
    reachable X ⟨1,[[(0,false)],[(0,true)]]⟩ ∨ ∃ Y, good Y ∧ reduced Y ∧ reachable X Y := by
  rcases X with ⟨n,faces⟩
  change faces.length=1 at hs
  obtain ⟨u,hu⟩ := List.length_eq_one_iff.mp hs
  let w := u.map SurfaceWordAlphabet.asDart
  have eq : raw (Dyck.oneFace w) = ⟨n,faces⟩ := by
    change (⟨n,[w.map code]⟩ : Family)=_
    rw [hu]
    simp [w,List.map_map,Function.comp_def,code_read]
  rw [←eq] at vx ⊢
  cases cancelInversePairs w (valid_of_good _ vx) with
  | sphere he => exact Or.inl (from_chain he)
  | reduced r => exact Or.inr ⟨_,good_of_valid _ r.valid,(reduced_iff r.word).mpr r.reduced,from_chain r.equivalent⟩
end
end PoincareRawPolygon
end

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R2_H1_R1.H1 :=
  PoincareRawPolygon.cancel
