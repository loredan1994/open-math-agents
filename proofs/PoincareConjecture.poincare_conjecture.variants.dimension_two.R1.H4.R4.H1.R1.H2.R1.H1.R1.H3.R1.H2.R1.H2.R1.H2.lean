import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Induct on the number of faces

Merging faces leaves at least three outer sides on every surviving face. The final
single face drops its now redundant face coordinate.
-/
open Set
namespace PoincarePeel

/-- A presentation with only one face is the quotient of that single marked disk. -/
def H1 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (r : ℝ) : D := ⟨Real.fourierChar r, (Real.fourierChar r).2.le⟩
  let Q (w : List (ℕ × Bool)) := Quot (fun a b : D =>
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, a = z ((i+t)/w.length) ∧
      b = z ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length))
  let P (w : List (List (ℕ × Bool))) := Quot (fun a b : Fin w.length × D =>
    ∃ (i : Fin (w.get a.1).length) (j : Fin (w.get b.1).length),
      (a.1 ≠ b.1 ∨ i.val ≠ j.val) ∧ ((w.get a.1).get i).1 = ((w.get b.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, a.2 = z ((i+t)/(w.get a.1).length) ∧ b.2 =
        z ((j + if ((w.get a.1).get i).2 = ((w.get b.1).get j).2 then (t:ℝ) else 1-t)/(w.get b.1).length))
  ∀ u : List (ℕ × Bool), Nonempty (P [u] ≃ₜ Q u)

/-- Fuse two adjacent polygons while keeping every surviving face and side identification. -/
def H2 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (r : ℝ) : D := ⟨Real.fourierChar r, (Real.fourierChar r).2.le⟩
  let P (w : List (List (ℕ × Bool))) := Quot (fun a b : Fin w.length × D =>
    ∃ (i : Fin (w.get a.1).length) (j : Fin (w.get b.1).length),
      (a.1 ≠ b.1 ∨ i.val ≠ j.val) ∧ ((w.get a.1).get i).1 = ((w.get b.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, a.2 = z ((i+t)/(w.get a.1).length) ∧ b.2 =
        z ((j + if ((w.get a.1).get i).2 = ((w.get b.1).get j).2 then (t:ℝ) else 1-t)/(w.get b.1).length))
  let Valid (w : List (List (ℕ × Bool))) := w ≠ [] ∧ (∀ u ∈ w, 3 ≤ u.length) ∧
    (∀ e, (w.flatten.filter (fun k => k.1 == e)).length ≤ 2) ∧
    ∀ i j : Fin w.length, Relation.ReflTransGen (fun i j : Fin w.length =>
      ∃ (e : ℕ) (a b : Bool), (e,a) ∈ w.get i ∧ (e,b) ∈ w.get j) i j
  ∀ w, Valid w → 1 < w.length →
    ∃ v, v.length < w.length ∧ Valid v ∧ Nonempty (P w ≃ₜ P v)

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro single merge
  let D := Metric.closedBall (0 : ℂ) 1
  let z (r : ℝ) : D := ⟨Real.fourierChar r, (Real.fourierChar r).2.le⟩
  let Q (w : List (ℕ × Bool)) := Quot (fun a b : D =>
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, a = z ((i+t)/w.length) ∧
      b = z ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length))
  let P (w : List (List (ℕ × Bool))) := Quot (fun a b : Fin w.length × D =>
    ∃ (i : Fin (w.get a.1).length) (j : Fin (w.get b.1).length),
      (a.1 ≠ b.1 ∨ i.val ≠ j.val) ∧ ((w.get a.1).get i).1 = ((w.get b.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, a.2 = z ((i+t)/(w.get a.1).length) ∧ b.2 =
        z ((j + if ((w.get a.1).get i).2 = ((w.get b.1).get j).2 then (t:ℝ) else 1-t)/(w.get b.1).length))
  let Valid (w : List (List (ℕ × Bool))) := w ≠ [] ∧ (∀ u ∈ w, 3 ≤ u.length) ∧
    (∀ e, (w.flatten.filter (fun k => k.1 == e)).length ≤ 2) ∧
    ∀ i j : Fin w.length, Relation.ReflTransGen (fun i j : Fin w.length =>
      ∃ (e : ℕ) (a b : Bool), (e,a) ∈ w.get i ∧ (e,b) ∈ w.get j) i j
  have finish (w : List (List (ℕ × Bool))) (hw : Valid w) :
      ∃ v : List (ℕ × Bool), v ≠ [] ∧ (∀ e, (v.filter (fun k => k.1 == e)).length ≤ 2) ∧ Nonempty (P w ≃ₜ Q v) := by
    induction w using (measure List.length).wf.induction with
    | h w ih =>
      by_cases hm : 1<w.length
      · obtain ⟨v,hlt,hv,⟨E⟩⟩ := merge w hw hm
        obtain ⟨u,hu,hcu,⟨g⟩⟩ := ih v hlt hv
        exact ⟨u,hu,hcu,⟨E.trans g⟩⟩
      · obtain ⟨hne,hge,hce,_⟩ := hw
        rcases w with _|⟨u,w⟩
        · contradiction
        · rcases w with _|⟨t,w⟩
          · refine ⟨u,?_,?_,single u⟩
            · have hg := hge u (by simp)
              intro hh
              simp [hh] at hg
            · simpa using hce
          · simp at hm
  intro w hw htr hc hd
  exact finish w ⟨hw,fun u hu => (htr u hu).ge,hc,hd⟩

end PoincarePeel

/-!
# Expose one common edge and fuse its polygon disks

A shared edge can be placed last on one face and first on the other, with opposite
orientations. Removing this seam then preserves every remaining face identification.
-/
open Set
namespace PoincarePairStep

/-- Choose adjacent faces and rotate their common side into opposite, end-to-start positions. -/
def H1 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (r : ℝ) : D := ⟨Real.fourierChar r, (Real.fourierChar r).2.le⟩
  let P (w : List (List (ℕ × Bool))) := Quot (fun a b : Fin w.length × D =>
    ∃ (i : Fin (w.get a.1).length) (j : Fin (w.get b.1).length),
      (a.1 ≠ b.1 ∨ i.val ≠ j.val) ∧ ((w.get a.1).get i).1 = ((w.get b.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, a.2 = z ((i+t)/(w.get a.1).length) ∧ b.2 =
        z ((j + if ((w.get a.1).get i).2 = ((w.get b.1).get j).2 then (t:ℝ) else 1-t)/(w.get b.1).length))
  let Valid (w : List (List (ℕ × Bool))) := w ≠ [] ∧ (∀ u ∈ w, 3 ≤ u.length) ∧
    (∀ e, (w.flatten.filter (fun k => k.1 == e)).length ≤ 2) ∧
    ∀ i j : Fin w.length, Relation.ReflTransGen (fun i j : Fin w.length =>
      ∃ (e : ℕ) (a b : Bool), (e,a) ∈ w.get i ∧ (e,b) ∈ w.get j) i j
  ∀ w, Valid w → 1 < w.length →
    ∃ (u v : List (ℕ × Bool)) (e : ℕ) (rest : List (List (ℕ × Bool))),
      0 < u.length ∧ 0 < v.length ∧ (∀ k ∈ u ++ v ++ rest.flatten, k.1 ≠ e) ∧
      ((u++v)::rest).length < w.length ∧ Valid ((u++v)::rest) ∧
      Nonempty (P w ≃ₜ P ((u++[(e,true)])::((e,false)::v)::rest))

/-- Two marked disks sharing an oppositely oriented side can be merged in any ambient family. -/
def H2 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (r : ℝ) : D := ⟨Real.fourierChar r, (Real.fourierChar r).2.le⟩
  let P (w : List (List (ℕ × Bool))) := Quot (fun a b : Fin w.length × D =>
    ∃ (i : Fin (w.get a.1).length) (j : Fin (w.get b.1).length),
      (a.1 ≠ b.1 ∨ i.val ≠ j.val) ∧ ((w.get a.1).get i).1 = ((w.get b.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, a.2 = z ((i+t)/(w.get a.1).length) ∧ b.2 =
        z ((j + if ((w.get a.1).get i).2 = ((w.get b.1).get j).2 then (t:ℝ) else 1-t)/(w.get b.1).length))
  ∀ (u v : List (ℕ × Bool)) (e : ℕ) (rest : List (List (ℕ × Bool))),
    0 < u.length → 0 < v.length → (∀ k ∈ u ++ v ++ rest.flatten, k.1 ≠ e) →
    Nonempty (P ((u++[(e,true)])::((e,false)::v)::rest) ≃ₜ P ((u++v)::rest))

theorem main : H1 → H2 → PoincarePeel.H2 := by
  intro choose fuse w hw hn
  obtain ⟨u,v,e,rest,hu,hv,fresh,hlt,hvalid,⟨h⟩⟩ := choose w hw hn
  obtain ⟨g⟩ := fuse u v e rest hu hv fresh
  exact ⟨_,hlt,hvalid,⟨h.trans g⟩⟩

end PoincarePairStep

/-!
# Exposing and contracting a dual edge

Moving and orienting two faces preserves the indexed quotient. Once their common
side is in the marked position, contraction acts directly on the finite dual graph.
-/
open Set
namespace PoincareChoiceStep

/-- Bring two adjacent faces to the front, with their shared side oppositely oriented. -/
def H1 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (r : ℝ) : D := ⟨Real.fourierChar r, (Real.fourierChar r).2.le⟩
  let P (w : List (List (ℕ × Bool))) := Quot (fun a b : Fin w.length × D =>
    ∃ (i : Fin (w.get a.1).length) (j : Fin (w.get b.1).length),
      (a.1 ≠ b.1 ∨ i.val ≠ j.val) ∧ ((w.get a.1).get i).1 = ((w.get b.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, a.2 = z ((i+t)/(w.get a.1).length) ∧ b.2 =
        z ((j + if ((w.get a.1).get i).2 = ((w.get b.1).get j).2 then (t:ℝ) else 1-t)/(w.get b.1).length))
  let Valid (w : List (List (ℕ × Bool))) := w ≠ [] ∧ (∀ u ∈ w, 3 ≤ u.length) ∧
    (∀ e, (w.flatten.filter (fun k => k.1 == e)).length ≤ 2) ∧
    ∀ i j : Fin w.length, Relation.ReflTransGen (fun i j : Fin w.length =>
      ∃ (e : ℕ) (a b : Bool), (e,a) ∈ w.get i ∧ (e,b) ∈ w.get j) i j
  ∀ w, Valid w → 1 < w.length →
    ∃ (u v : List (ℕ × Bool)) (e : ℕ) (rest : List (List (ℕ × Bool))),
      let a := (u++[(e,true)])::((e,false)::v)::rest
      a.length = w.length ∧ Valid a ∧ Nonempty (P w ≃ₜ P a)

/-- After the shared side is exposed, contraction preserves dual connectivity and all size bounds. -/
def H2 : Prop :=
  let Valid (w : List (List (ℕ × Bool))) := w ≠ [] ∧ (∀ u ∈ w, 3 ≤ u.length) ∧
    (∀ e, (w.flatten.filter (fun k => k.1 == e)).length ≤ 2) ∧
    ∀ i j : Fin w.length, Relation.ReflTransGen (fun i j : Fin w.length =>
      ∃ (e : ℕ) (a b : Bool), (e,a) ∈ w.get i ∧ (e,b) ∈ w.get j) i j
  ∀ (u v : List (ℕ × Bool)) (e : ℕ) (rest : List (List (ℕ × Bool))),
    Valid ((u++[(e,true)])::((e,false)::v)::rest) →
    0 < u.length ∧ 0 < v.length ∧ (∀ k ∈ u ++ v ++ rest.flatten, k.1 ≠ e) ∧ Valid ((u++v)::rest)

theorem main : H1 → H2 → PoincarePairStep.H1 := by
  intro expose contract w hw hn
  obtain ⟨u,v,e,rest,hlen,hvalid,h⟩ := expose w hw hn
  obtain ⟨hu,hv,hfresh,hnew⟩ := contract u v e rest hvalid
  refine ⟨u,v,e,rest,hu,hv,hfresh,?_,hnew,h⟩
  simp only [List.length_cons] at hlen ⊢
  omega

end PoincareChoiceStep

/-! Drop the face index on a one-face polygonal gluing. -/
open Set

theorem PoincarePeel.single : PoincarePeel.H1 := by
  intro w
  letI : Subsingleton (Fin [w].length) := inferInstanceAs (Subsingleton (Fin 1))
  let D := Metric.closedBall (0:ℂ) 1
  let h : Fin [w].length × D ≃ₜ D := {
    toFun := Prod.snd
    invFun := fun x => (0,x)
    left_inv := fun x => Prod.ext (Subsingleton.elim _ _) rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_snd
    continuous_invFun := continuous_const.prodMk continuous_id }
  refine ⟨Homeomorph.Quot.congr h ?_⟩
  rintro ⟨i,x⟩ ⟨j,y⟩
  have hi : i=0 := Subsingleton.elim _ _
  have hj : j=0 := Subsingleton.elim _ _
  subst i j
  constructor
  · rintro ⟨i,j,hd,hn,t,hx,hy⟩
    exact ⟨i,j,fun eq => hd.elim (fun f => f rfl) (fun f => f (congrArg Fin.val eq)),hn,t,hx,hy⟩
  · rintro ⟨i,j,hd,hn,t,hx,hy⟩
    exact ⟨i,j,Or.inr (fun eq => hd (Fin.ext eq)),hn,t,hx,hy⟩

/-!
# Glue two marked polygon disks along a side
Adapted from mccorvie/classification-of-surfaces at e3c7230fe78d7b056a415d9ecae6f77887046b32.
Copyright (c) 2026 ClassificationOfSurfaces contributors. Licensed under Apache-2.0.
-/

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
namespace Side
end Side
namespace ParameterDirection
end ParameterDirection
namespace Identification
end Identification
end PolygonGluing
end ClassificationOfSurfaces
end Topology
end LeanEval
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


namespace PoincareDiskFusion
open Set
open LeanEval.Topology.ClassificationOfSurfaces
open DiskSquare
noncomputable section
abbrev D := Metric.closedBall (0 : ℂ) 1
abbrev I := Icc (0:ℝ) 1
def z (t : ℝ) : D := ⟨Real.fourierChar t,(Real.fourierChar t).2.le⟩
def seam (l r : ℕ) (x y : D ⊕ D) :=
  ∃ t : I, x = .inl (z ((l+t)/(l+1:ℝ))) ∧ y = .inr (z ((1-t)/(r+1:ℝ)))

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

def changePair (l r : ℕ) : ChildPair l r ≃ₜ D ⊕ D :=
  (disk (l+1)).sumCongr (disk (r+1))

theorem forward {l r : ℕ} {x y : ChildPair l r} (h : ParamChildSeamGenerator l r x y) :
    seam l r (changePair l r x) (changePair l r y) := by
  cases h with
  | glue t =>
    refine ⟨t,?_,?_⟩
    · change Sum.inl (disk _ (PolygonCell.side _ _)) = _
      rw [disk_side]
      simp
    · change Sum.inr (disk _ (PolygonCell.side _ _)) = _
      rw [disk_side]
      simp

theorem backward {l r : ℕ} {x y : D ⊕ D} (h : seam l r x y) :
    ParamChildSeamGenerator l r ((changePair l r).symm x) ((changePair l r).symm y) := by
  obtain ⟨t,rfl,rfl⟩ := h
  have a : changePair l r (Sum.inl (PolygonCell.side (Fin.last l) t)) =
      Sum.inl (z ((l+t)/(l+1:ℝ))) := by
    change Sum.inl (disk _ (PolygonCell.side _ _)) = _
    rw [disk_side]
    simp
  have b : changePair l r (Sum.inr (PolygonCell.side (0:Fin (r+1)) (unitInterval.symm t))) =
      Sum.inr (z ((1-t)/(r+1:ℝ))) := by
    change Sum.inr (disk _ (PolygonCell.side _ _)) = _
    rw [disk_side]
    simp
  rw [← a,← b,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
  exact .glue t

def adapt (l r : ℕ) : ParamChildGluing l r ≃ₜ Quot (seam l r) := by
  let f : ParamChildGluing l r → Quot (seam l r) := Quotient.lift (fun x => Quot.mk _ (changePair l r x)) (by
    intro x y h
    change Relation.EqvGen _ x y at h
    induction h with
    | rel _ _ h => exact Quot.sound (forward h)
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)
  let g : Quot (seam l r) → ParamChildGluing l r := Quot.lift
    (fun x => @Quotient.mk'' (ChildPair l r) (paramChildSeamSetoid l r) ((changePair l r).symm x))
    (by intro x y h; exact Quotient.sound (Relation.EqvGen.rel _ _ (backward h)))
  exact {
    toFun := f
    invFun := g
    left_inv := by
      rintro ⟨x⟩
      change Quotient.mk _ ((changePair l r).symm (changePair l r x)) = _
      rw [Homeomorph.symm_apply_apply]
      rfl
    right_inv := by
      rintro ⟨x⟩
      change Quot.mk _ (changePair l r ((changePair l r).symm x)) = _
      rw [Homeomorph.apply_symm_apply]
    continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp (changePair l r).continuous)
    continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp (changePair l r).symm.continuous) }

def fusion (l r : ℕ) (hl : 0<l) (hr : 0<r) : D ≃ₜ Quot (seam l r) :=
  (disk (l+r)).symm.trans ((sourceChildGluingHomeomorph l r hl hr).trans (adapt l r))

theorem fusion_left (l r : ℕ) (hl : 0<l) (hr : 0<r) (i : Fin l) (t : I) :
    fusion l r hl hr (z ((i+t)/(l+r:ℝ))) = Quot.mk (seam l r) (.inl (z ((i+t)/(l+1:ℝ)))) := by
  have hz := disk_side (Fin.castAdd r i) t
  simp only [Fin.val_castAdd,Nat.cast_add] at hz
  rw [← hz]
  change adapt l r (sourceChildGluingHomeomorph l r hl hr ((disk _).symm ((disk _) _))) = _
  rw [Homeomorph.symm_apply_apply,sourceChildGluingHomeomorph_left_side]
  change Quot.mk _ (Sum.inl (disk _ (PolygonCell.side _ _))) = _
  rw [disk_side]
  simp

theorem fusion_right (l r : ℕ) (hl : 0<l) (hr : 0<r) (i : Fin r) (t : I) :
    fusion l r hl hr (z (((l:ℝ)+i+t)/(l+r:ℝ))) = Quot.mk (seam l r) (.inr (z (((i:ℝ)+1+t)/(r+1:ℝ)))) := by
  have hz := disk_side (Fin.natAdd l i) t
  simp only [Fin.val_natAdd,Nat.cast_add] at hz
  rw [← hz]
  change adapt l r (sourceChildGluingHomeomorph l r hl hr ((disk _).symm ((disk _) _))) = _
  rw [Homeomorph.symm_apply_apply,sourceChildGluingHomeomorph_right_side]
  change Quot.mk _ (Sum.inr (disk _ (PolygonCell.side _ _))) = _
  rw [disk_side]
  simp
end
end PoincareDiskFusion

namespace PoincareMarkedFusion
open Set PoincareDiskFusion
noncomputable section
abbrev L := ℕ × Bool
abbrev W := List L
abbrev Ws := List W
abbrev Face (w : Ws) := Fin w.length
abbrev Occ (w : Ws) := Σ f : Face w, Fin (w.get f).length
abbrev X (w : Ws) := Face w × D
def lab {w : Ws} (o : Occ w) : L := (w.get o.1).get o.2
def point {w : Ws} (o : Occ w) (t : I) : X w :=
  (o.1,z ((o.2+t)/(w.get o.1).length))
def orient (l : L) (t : I) : I := if l.2 then t else unitInterval.symm t
def edge {w : Ws} (o : Occ w) (t : I) : X w := point o (orient (lab o) t)
def Gen (w : Ws) (x y : X w) := ∃ o p : Occ w, o ≠ p ∧ (lab o).1 = (lab p).1 ∧
  ∃ t : I, x = edge o t ∧ y = edge p t

def Raw (w : Ws) (a b : X w) :=
  ∃ (i : Fin (w.get a.1).length) (j : Fin (w.get b.1).length),
    (a.1 ≠ b.1 ∨ i.val ≠ j.val) ∧ ((w.get a.1).get i).1 = ((w.get b.1).get j).1 ∧
    ∃ t : I, a.2 = z ((i+t)/(w.get a.1).length) ∧ b.2 =
      z ((j + if ((w.get a.1).get i).2 = ((w.get b.1).get j).2 then (t:ℝ) else 1-t)/(w.get b.1).length)

def key {w : Ws} (o : Occ w) : ℕ × ℕ := (o.1.val,o.2.val)
theorem key_inj {w : Ws} : Function.Injective (key (w:=w)) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  have h1 : i=i' := Fin.ext (congrArg Prod.fst h)
  subst i'
  have h2 : j=j' := Fin.ext (congrArg Prod.snd h)
  subst j'
  rfl

theorem orient_orient (a : L) (t : I) : orient a (orient a t) = t := by
  rcases a with ⟨a,_|_⟩ <;> simp [orient]
theorem orient_change (a b : L) (t : I) :
    ((orient b (orient a t)):ℝ) = (if a.2=b.2 then (t:ℝ) else 1-t) := by
  rcases a with ⟨a,_|_⟩ <;> rcases b with ⟨b,_|_⟩ <;> simp [orient]
theorem raw_iff (w : Ws) (x y : X w) : Raw w x y ↔ Gen w x y := by
  constructor
  · obtain ⟨f,x⟩:=x
    obtain ⟨g,y⟩:=y
    rintro ⟨i,j,hd,hl,t,hx,hy⟩
    let o : Occ w := ⟨f,i⟩
    let p : Occ w := ⟨g,j⟩
    refine ⟨o,p,?_,hl,orient (lab o) t,?_,?_⟩
    · intro he
      rcases hd with ne|ne
      · exact ne (congrArg Sigma.fst he)
      · exact ne (congrArg (fun k : Occ w => k.2.val) he)
    · refine Prod.ext ?_ ?_
      · rfl
      simp only [edge,orient_orient]
      exact hx
    · refine Prod.ext ?_ ?_
      · rfl
      simp only [edge,point,orient_change]
      exact hy
  · rintro ⟨o,p,hd,hn,t,rfl,rfl⟩
    use o.2,p.2
    refine ⟨?_,hn,orient (lab o) t,rfl,?_⟩
    · by_contra! h
      exact hd (key_inj (Prod.ext (congrArg Fin.val h.1) h.2))
    · have hh := orient_change (lab o) (lab p) (orient (lab o) t)
      rw [orient_orient] at hh
      change z ((p.2+(orient (lab p) t:ℝ))/(w.get p.1).length) = _
      rw [hh]
      rfl

variable (u v : W) (e : ℕ) (rest : Ws)
abbrev A := (u++[(e,true)])::((e,false)::v)::rest
abbrev B := (u++v)::rest
abbrev Slots := (Fin u.length) ⊕ ((Fin v.length) ⊕ Occ rest)

def old (k : Slots u v rest) : Occ (A u v e rest) :=
  match k with
  | .inl i => ⟨0,⟨i.val,by simp [A]⟩⟩
  | .inr (.inl j) => ⟨(0:Fin (rest.length+1)).succ,j.succ⟩
  | .inr (.inr p) => ⟨p.1.succ.succ,p.2⟩
def new (k : Slots u v rest) : Occ (B u v rest) :=
  match k with
  | .inl i => ⟨0,⟨i.val,by simp [B]; omega⟩⟩
  | .inr (.inl j) => ⟨0,⟨u.length+j.val,by simp [B]⟩⟩
  | .inr (.inr p) => ⟨p.1.succ,p.2⟩
def leftSeam : Occ (A u v e rest) := ⟨0,⟨u.length,by simp [A]⟩⟩
def rightSeam : Occ (A u v e rest) := ⟨(0:Fin (rest.length+1)).succ,(0 : Fin (v.length+1))⟩
def label (k : Slots u v rest) : L :=
  match k with
  | .inl i => u.get i
  | .inr (.inl j) => v.get j
  | .inr (.inr p) => lab p

theorem old_lab (k : Slots u v rest) : lab (old u v e rest k) = label u v rest k := by
  rcases k with i|j|p
  · change (u++[(e,true)])[i.val] = u[i.val]
    exact List.getElem_append_left i.isLt
  · rfl
  · rfl
theorem new_lab (k : Slots u v rest) : lab (new u v rest k) = label u v rest k := by
  rcases k with i|j|p
  · change (u++v)[i.val] = u[i.val]
    exact List.getElem_append_left i.isLt
  · change (u++v)[u.length+j.val] = v[j.val]
    simp
  · rfl
theorem ls_lab : lab (leftSeam u v e rest) = (e,true) := by
  change (u++[(e,true)])[u.length] = _
  simp
theorem rs_lab : lab (rightSeam u v e rest) = (e,false) := rfl

def oldKey (k : Slots u v rest) : ℕ × ℕ := match k with
  | .inl i => (0,i.val) | .inr (.inl i) => (1,i.val+1)
  | .inr (.inr p) => (p.1.val+2,p.2.val)
def newKey (k : Slots u v rest) : ℕ × ℕ := match k with
  | .inl i => (0,i.val) | .inr (.inl i) => (0,u.length+i.val)
  | .inr (.inr p) => (p.1.val+1,p.2.val)
theorem key_old (k : Slots u v rest) : key (old u v e rest k) = oldKey u v rest k := by
  rcases k with i|i|p <;> rfl
theorem key_new (k : Slots u v rest) : key (new u v rest k) = newKey u v rest k := by
  rcases k with i|i|p <;> rfl

theorem old_inj : Function.Injective (old u v e rest) := by
  intro k k' he
  have hh := congrArg key he
  simp only [key_old] at hh
  rcases k with i|i|p <;> rcases k' with j|j|q <;> simp [oldKey] at hh ⊢ <;> try omega
  all_goals first | exact Fin.ext hh | exact key_inj (Prod.ext hh.1 hh.2)
theorem new_inj : Function.Injective (new u v rest) := by
  intro k k' he
  have hh := congrArg key he
  simp only [key_new] at hh
  rcases k with i|i|p <;> rcases k' with j|j|q <;> simp [newKey] at hh ⊢ <;> try omega
  all_goals first | exact Fin.ext hh | exact key_inj (Prod.ext hh.1 hh.2)

theorem new_surj : Function.Surjective (new u v rest) := by
  rintro ⟨f,i⟩
  induction f using Fin.cases with
  | zero =>
    by_cases h : i.val<u.length
    · exact ⟨.inl ⟨i.val,h⟩,key_inj rfl⟩
    · have hi : i.val < u.length+v.length := by simpa [B] using i.isLt
      refine ⟨.inr (.inl ⟨i.val-u.length,by omega⟩),key_inj ?_⟩
      refine Prod.ext ?_ ?_
      · rfl
      change u.length+(i.val-u.length)=i.val
      omega
  | succ f => exact ⟨.inr (.inr ⟨f,i⟩),rfl⟩

theorem old_cases (p : Occ (A u v e rest)) :
    p=leftSeam u v e rest ∨ p=rightSeam u v e rest ∨ ∃ k, p=old u v e rest k := by
  obtain ⟨f,i⟩ := p
  induction f using Fin.cases with
  | zero =>
    by_cases h : i.val<u.length
    · exact Or.inr (Or.inr ⟨.inl ⟨i.val,h⟩,key_inj rfl⟩)
    · have hi : i.val < u.length+1 := by simpa [A] using i.isLt
      exact Or.inl (key_inj (Prod.ext rfl (show i.val=u.length by omega)))
  | succ f =>
    induction f using Fin.cases with
    | zero =>
      induction i using Fin.cases with
      | zero => exact Or.inr (Or.inl rfl)
      | succ j => exact Or.inr (Or.inr ⟨.inr (.inl j),rfl⟩)
    | succ f => exact Or.inr (Or.inr ⟨.inr (.inr ⟨f,i⟩),rfl⟩)

theorem label_fresh (fresh : ∀ k ∈ u ++ v ++ rest.flatten, k.1 ≠ e) (k : Slots u v rest) :
    (label u v rest k).1 ≠ e := by
  rcases k with i|j|p
  · exact fresh _ (List.mem_append_left _ (List.mem_append_left _ (List.get_mem u i)))
  · exact fresh _ (List.mem_append_left _ (List.mem_append_right _ (List.get_mem v j)))
  · exact fresh _ (List.mem_append_right _ (List.mem_flatten.mpr ⟨rest.get p.1,List.get_mem _ _,List.get_mem _ _⟩))

abbrev a₀ : Face (A u v e rest) := 0
abbrev a₁ : Face (A u v e rest) := (0:Fin (rest.length+1)).succ
abbrev b₀ : Face (B u v rest) := 0

def seed : D ⊕ D → Quot (Gen (A u v e rest)) :=
  Sum.elim (fun x => Quot.mk _ (a₀ u v e rest,x)) (fun x => Quot.mk _ (a₁ u v e rest,x))

theorem seed_rel {x y : D ⊕ D} (h : seam u.length v.length x y) :
    seed u v e rest x = seed u v e rest y := by
  obtain ⟨t,rfl,rfl⟩ := h
  apply Quot.sound
  refine ⟨leftSeam u v e rest,rightSeam u v e rest,?_,?_,t,?_,?_⟩
  · intro h
    have he := congrArg (fun p : Occ _ => p.1.val) h
    exact Nat.zero_ne_one he
  · rw [ls_lab,rs_lab]
  · unfold edge
    rw [ls_lab]
    refine Prod.ext ?_ ?_
    · rfl
    change z _ = z ((u.length + (t:ℝ))/(u++[(e,true)]).length)
    simp
  · unfold edge
    rw [rs_lab]
    refine Prod.ext ?_ ?_
    · rfl
    simp [point,rightSeam,orient,A]

def liftSeed : Quot (seam u.length v.length) → Quot (Gen (A u v e rest)) :=
  Quot.lift (seed u v e rest) (fun _ _ h => seed_rel u v e rest h)

theorem continuous_liftSeed : Continuous (liftSeed u v e rest) := by
  apply continuous_quot_lift
  exact Continuous.sumElim (continuous_quot_mk.comp (continuous_const.prodMk continuous_id))
    (continuous_quot_mk.comp (continuous_const.prodMk continuous_id))

variable (hu : 0<u.length) (hv : 0<v.length)

def down (x : X (A u v e rest)) : X (B u v rest) :=
  let h := fusion u.length v.length hu hv
  Fin.cases (fun t : D => (b₀ u v rest,h.symm (Quot.mk _ (Sum.inl t))))
    (Fin.cases (fun t : D => (b₀ u v rest,h.symm (Quot.mk _ (Sum.inr t))))
      (fun k t => (k.succ,t))) x.1 x.2

def up (x : X (B u v rest)) : Quot (Gen (A u v e rest)) :=
  Fin.cases (fun t : D => liftSeed u v e rest (fusion u.length v.length hu hv t))
    (fun k t => Quot.mk _ (k.succ.succ,t)) x.1 x.2

theorem continuous_down : Continuous (down u v e rest hu hv) := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  induction i using Fin.cases with
  | zero =>
    exact continuous_const.prodMk ((fusion _ _ hu hv).symm.continuous.comp (continuous_quot_mk.comp continuous_inl))
  | succ i =>
    induction i using Fin.cases with
    | zero => exact continuous_const.prodMk ((fusion _ _ hu hv).symm.continuous.comp (continuous_quot_mk.comp continuous_inr))
    | succ i => exact continuous_const.prodMk continuous_id

theorem continuous_up : Continuous (up u v e rest hu hv) := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  induction i using Fin.cases with
  | zero => exact (continuous_liftSeed u v e rest).comp (fusion _ _ hu hv).continuous
  | succ i => exact continuous_quot_mk.comp (continuous_const.prodMk continuous_id)

theorem down_point (k : Slots u v rest) (t : I) :
    down u v e rest hu hv (point (old u v e rest k) t) = point (new u v rest k) t := by
  rcases k with i|j|p
  · refine Prod.ext ?_ ?_
    · rfl
    have h := congrArg (fusion _ _ hu hv).symm (fusion_left _ _ hu hv i t)
    rw [Homeomorph.symm_apply_apply] at h
    change (fusion _ _ hu hv).symm (Quot.mk _ (Sum.inl (z _))) = z _
    simpa [point,A,B,old,new] using h.symm
  · refine Prod.ext ?_ ?_
    · rfl
    have h := congrArg (fusion _ _ hu hv).symm (fusion_right _ _ hu hv j t)
    rw [Homeomorph.symm_apply_apply] at h
    change (fusion _ _ hu hv).symm (Quot.mk _ (Sum.inr (z _))) = z _
    simpa [point,A,B,old,new] using h.symm
  · rfl

theorem up_point (k : Slots u v rest) (t : I) :
    up u v e rest hu hv (point (new u v rest k) t) = Quot.mk _ (point (old u v e rest k) t) := by
  rcases k with i|j|p
  · change liftSeed u v e rest (fusion _ _ hu hv (z _)) = _
    have h := congrArg (liftSeed u v e rest) (fusion_left _ _ hu hv i t)
    simpa [point,A,B,old,new,liftSeed,seed] using h
  · change liftSeed u v e rest (fusion _ _ hu hv (z _)) = _
    have h := congrArg (liftSeed u v e rest) (fusion_right _ _ hu hv j t)
    simpa [point,A,B,old,new,liftSeed,seed] using h
  · rfl

theorem down_edge (k : Slots u v rest) (t : I) :
    down u v e rest hu hv (edge (old u v e rest k) t) = edge (new u v rest k) t := by
  simp only [edge,old_lab,new_lab,down_point]
theorem up_edge (k : Slots u v rest) (t : I) :
    up u v e rest hu hv (edge (new u v rest k) t) = Quot.mk _ (edge (old u v e rest k) t) := by
  simp only [edge,old_lab,new_lab,up_point]


theorem down_seam (t : I) :
    down u v e rest hu hv (edge (leftSeam u v e rest) t) =
    down u v e rest hu hv (edge (rightSeam u v e rest) t) := by
  unfold edge
  rw [ls_lab,rs_lab]
  refine Prod.ext ?_ ?_
  · rfl
  · apply congrArg (fusion _ _ hu hv).symm
    apply Quot.sound
    refine ⟨t,?_,?_⟩
    · simp [point,leftSeam,orient,A]
    · simp [point,rightSeam,orient,A]

variable (fresh : ∀ k ∈ u ++ v ++ rest.flatten, k.1 ≠ e)

include fresh in
theorem down_rel {x y : X (A u v e rest)} (rel : Gen (A u v e rest) x y) :
    Quot.mk (Gen (B u v rest)) (down u v e rest hu hv x) =
    Quot.mk _ (down u v e rest hu hv y) := by
  obtain ⟨o,p,hd,hl,t,rfl,rfl⟩ := rel
  rcases old_cases u v e rest o with rfl|rfl|⟨i,rfl⟩ <;>
    rcases old_cases u v e rest p with rfl|rfl|⟨j,rfl⟩
  · exact (hd rfl).elim
  · rw [down_seam]
  · exact (label_fresh u v e rest fresh j (by simpa only [ls_lab,old_lab] using hl.symm)).elim
  · rw [down_seam]
  · exact (hd rfl).elim
  · exact (label_fresh u v e rest fresh j (by simpa only [rs_lab,old_lab] using hl.symm)).elim
  · exact (label_fresh u v e rest fresh i (by simpa only [ls_lab,old_lab] using hl)).elim
  · exact (label_fresh u v e rest fresh i (by simpa only [rs_lab,old_lab] using hl)).elim
  · rw [down_edge,down_edge]
    apply Quot.sound
    refine ⟨new u v rest i,new u v rest j,fun he => hd (congrArg (old u v e rest) (new_inj u v rest he)),?_,t,rfl,rfl⟩
    simpa only [new_lab,old_lab] using hl

theorem up_rel {x y : X (B u v rest)} (h : Gen (B u v rest) x y) :
    up u v e rest hu hv x = up u v e rest hu hv y := by
  obtain ⟨i,j,hd,hl,t,rfl,rfl⟩ := h
  obtain ⟨i,rfl⟩ := new_surj u v rest i
  obtain ⟨j,rfl⟩ := new_surj u v rest j
  rw [up_edge,up_edge]
  exact Quot.sound ⟨old u v e rest i,old u v e rest j,
    fun he => hd (congrArg (new u v rest) (old_inj u v e rest he)),by simpa only [new_lab,old_lab] using hl,t,rfl,rfl⟩

def project : Quot (Gen (A u v e rest)) → Quot (Gen (B u v rest)) :=
  Quot.lift (fun x => Quot.mk _ (down u v e rest hu hv x)) (fun _ _ h => down_rel u v e rest hu hv fresh h)
def includeCell : Quot (Gen (B u v rest)) → Quot (Gen (A u v e rest)) :=
  Quot.lift (up u v e rest hu hv) (fun _ _ h => up_rel u v e rest hu hv h)

theorem project_seed (q : Quot (seam u.length v.length)) :
    project u v e rest hu hv fresh (liftSeed u v e rest q) =
      Quot.mk _ (b₀ u v rest,(fusion _ _ hu hv).symm q) := by
  obtain ⟨x|y⟩ := q <;> rfl

def merge : Quot (Gen (A u v e rest)) ≃ₜ Quot (Gen (B u v rest)) where
  toFun := project u v e rest hu hv fresh
  invFun := includeCell u v e rest hu hv
  left_inv := by
    rintro ⟨⟨i,x⟩⟩
    induction i using Fin.cases with
    | zero =>
      change liftSeed u v e rest (fusion _ _ hu hv ((fusion _ _ hu hv).symm (Quot.mk _ (Sum.inl x)))) = _
      rw [Homeomorph.apply_symm_apply]
      rfl
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        change liftSeed u v e rest (fusion _ _ hu hv ((fusion _ _ hu hv).symm (Quot.mk _ (Sum.inr x)))) = _
        rw [Homeomorph.apply_symm_apply]
        rfl
      | succ i => rfl
  right_inv := by
    rintro ⟨⟨i,x⟩⟩
    induction i using Fin.cases with
    | zero =>
      change project u v e rest hu hv fresh (liftSeed u v e rest (fusion _ _ hu hv x)) = _
      rw [project_seed,Homeomorph.symm_apply_apply]
    | succ i => rfl
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp (continuous_down u v e rest hu hv))
  continuous_invFun := continuous_quot_lift _ (continuous_up u v e rest hu hv)

include hu hv fresh in
theorem fuse_marked : Nonempty (Quot (Raw (A u v e rest)) ≃ₜ Quot (Raw (B u v rest))) :=
  ⟨(Homeomorph.Quot.congrRight (raw_iff _)).trans ((merge u v e rest hu hv fresh).trans
    (Homeomorph.Quot.congrRight (fun x y => (raw_iff _ x y).symm)))⟩

end
end PoincareMarkedFusion

/-!
# Rotating a signed polygon through one boundary side

Rotation of the disk by a full turn divided by the boundary length shifts each
parametrized edge to its successor, including the last edge across angle zero.
The unchanged signed labels then induce a homeomorphism on the glued polygons.
-/
namespace PoincareWordRotation
open Set
noncomputable section
abbrev D := Metric.closedBall (0 : ℂ) 1
abbrev Word := List (ℕ × Bool)
def z (t : ℝ) : D := ⟨Real.fourierChar t,(Real.fourierChar t).2.le⟩
def R (w : Word) (x y : D) :=
  ∃ i j : Fin w.length, i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
  ∃ t : Icc (0 : ℝ) 1, x = z ((i+t)/w.length) ∧
    y = z ((j+if (w.get i).2 = (w.get j).2 then (t:ℝ) else 1-t)/w.length)

def rotate (c : Circle) : D ≃ₜ D where
  toFun x := ⟨(c:ℂ)*x.val, by simpa only [Metric.mem_closedBall,dist_zero_right,norm_mul,Circle.norm_coe,one_mul] using x.2⟩
  invFun x := ⟨((c⁻¹:Circle):ℂ)*x.val, by simpa only [Metric.mem_closedBall,dist_zero_right,norm_mul,Circle.norm_coe,one_mul] using x.2⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  continuous_toFun := (by fun_prop : Continuous (fun x : D => (c:ℂ)*x.val)).subtype_mk _
  continuous_invFun := (by fun_prop : Continuous (fun x : D => ((c⁻¹:Circle):ℂ)*x.val)).subtype_mk _

theorem rotate_z (a t : ℝ) : rotate (Real.fourierChar a) (z t) = z (a+t) := by
  apply Subtype.ext
  simp [rotate,z,AddChar.map_add_eq_mul]

theorem z_add_one (t : ℝ) : z (t+1) = z t := by
  apply Subtype.ext
  simp [z,AddChar.map_add_eq_mul,Real.fourierChar_apply',Circle.exp_two_pi]

def ix (w : Word) (a : ℕ × Bool) : Fin (w++[a]).length ≃ Fin (a::w).length :=
  (finCongr (by simp)).trans (finRotate (w.length+1))

theorem ix_get (w : Word) (a : ℕ × Bool) (i : Fin (w++[a]).length) :
    (a::w).get (ix w a i) = (w++[a]).get i := by
  let j : Fin (w.length+1) := ⟨i.val,by simpa using i.isLt⟩
  change (a::w)[(finRotate _ j).val] = (w++[a])[i.val]
  by_cases hi : i.val < w.length
  · simp only [show (finRotate _ j).val = i.val+1 from congrArg Fin.val (finRotate_of_lt hi),List.getElem_cons_succ,List.getElem_append_left hi]
  · have eq : i.val = w.length := by have := j.isLt; dsimp [j] at this; omega
    have jl : j = Fin.last w.length := Fin.ext eq
    simp [jl,eq]

theorem ix_z (w : Word) (a : ℕ × Bool) (i : Fin (w++[a]).length) (t : ℝ) :
    rotate (Real.fourierChar (1/(w.length+1:ℝ))) (z ((i+t)/(w++[a]).length)) =
      z (((ix w a i:ℕ)+t)/(a::w).length) := by
  let j : Fin (w.length+1) := ⟨i.val,by simpa using i.isLt⟩
  rw [rotate_z]
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_one,zero_add]
  change z (1 / ((w.length:ℝ)+1) + (i.val+t)/((w.length:ℝ)+1)) =
    z (((finRotate _ j).val+t)/((w.length:ℝ)+1))
  by_cases hi : i.val < w.length
  · rw [show (finRotate _ j).val = i.val+1 from congrArg Fin.val (finRotate_of_lt hi)]
    push_cast
    congr 1
    ring
  · have eq : i.val = w.length := by have := j.isLt; dsimp [j] at this; omega
    have jl : j = Fin.last w.length := Fin.ext eq
    simp only [jl,finRotate_last,Fin.val_zero,Nat.cast_zero,zero_add,eq]
    rw [← z_add_one (t/((w.length:ℝ)+1))]
    congr 1
    field_simp
    ring

theorem rotate_word (a : ℕ × Bool) (w : Word) :
    Nonempty (Quot (R (a::w)) ≃ₜ Quot (R (w++[a]))) := by
  let h := rotate (Real.fourierChar (1/(w.length+1:ℝ)))
  let e := ix w a
  refine ⟨(Homeomorph.Quot.congr h (rX := R (w++[a])) (rY := R (a::w)) ?_).symm⟩
  intro x y
  constructor
  · rintro ⟨i,j,hd,hn,t,rfl,rfl⟩
    refine ⟨e i,e j,e.injective.ne hd,?_,t,ix_z w a i t,?_⟩
    · simpa only [e,ix_get] using hn
    · simpa only [e,ix_get] using ix_z w a j (if ((w++[a]).get i).2 = ((w++[a]).get j).2 then (t:ℝ) else 1-t)
  · rintro ⟨i,j,hd,hn,t,hx,hy⟩
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    simp only [e,ix_get] at hn hy
    exact ⟨i,j,fun eq => hd (congrArg e eq),hn,t,h.injective (hx.trans (ix_z w a i t).symm),
      h.injective (hy.trans (ix_z w a j _).symm)⟩
end
end PoincareWordRotation

namespace PoincareFaceMoves
open Set PoincareDiskFusion PoincareMarkedFusion
noncomputable section

def mark (u : W) (i : Fin u.length) (t : I) := z ((i+(orient (u.get i) t:ℝ))/u.length)
structure CellIso (u v : W) where
  idx : Fin u.length ≃ Fin v.length
  homeo : D ≃ₜ D
  name : ∀ i, (u.get i).1 = (v.get (idx i)).1
  marked : ∀ i t, homeo (mark u i t) = mark v (idx i) t
  names : (u.map Prod.fst).Perm (v.map Prod.fst)

namespace CellIso
def ident (u : W) : CellIso u u := ⟨.refl _,.refl _,fun _ => rfl,fun _ _ => rfl,.refl _⟩
def seq {u v w : W} (x : CellIso u v) (y : CellIso v w) : CellIso u w :=
  ⟨x.idx.trans y.idx,x.homeo.trans y.homeo,fun i => (x.name i).trans (y.name _),
   fun i t => (congrArg y.homeo (x.marked i t)).trans (y.marked _ t),x.names.trans y.names⟩
def inverse {u v : W} (x : CellIso u v) : CellIso v u where
  idx := x.idx.symm
  homeo := x.homeo.symm
  name j := by simpa only [Equiv.apply_symm_apply] using (x.name (x.idx.symm j)).symm
  marked i t := by
    apply x.homeo.injective
    rw [Homeomorph.apply_symm_apply,x.marked,Equiv.apply_symm_apply]
  names := x.names.symm

def rotate (a : L) (u : W) : CellIso (u++[a]) (a::u) where
  idx := PoincareWordRotation.ix u a
  homeo := PoincareWordRotation.rotate (Real.fourierChar (1/(u.length+1:ℝ)))
  name i := congrArg Prod.fst (PoincareWordRotation.ix_get u a i).symm
  marked i t := by
    unfold mark
    rw [PoincareWordRotation.ix_get]
    exact PoincareWordRotation.ix_z u a i _
  names := by simpa using (List.perm_append_comm (l₁:=u.map Prod.fst) (l₂:=[a.1]))

def cycle (u v : W) : CellIso (u++v) (v++u) := by
  induction u generalizing v with
  | nil => simpa using ident v
  | cons a u ih =>
    have h := (rotate a (u++v)).inverse
    rw [List.append_assoc] at h
    have g := ih (v++[a])
    rw [List.append_assoc,List.singleton_append] at g
    exact h.seq g

def flip (u : W) := u.reverse.map (fun k => (k.1,!k.2))
def reflDisk : D ≃ₜ D where
  toFun x := ⟨star x.val,by simpa only [Metric.mem_closedBall,dist_zero_right,norm_star] using x.2⟩
  invFun x := ⟨star x.val,by simpa only [Metric.mem_closedBall,dist_zero_right,norm_star] using x.2⟩
  left_inv x := Subtype.ext (star_star _)
  right_inv x := Subtype.ext (star_star _)
  continuous_toFun := by apply Continuous.subtype_mk; exact continuous_star.comp continuous_subtype_val
  continuous_invFun := by apply Continuous.subtype_mk; exact continuous_star.comp continuous_subtype_val
theorem refl_z (t : ℝ) : reflDisk (z t) = z (1-t) := by
  have h : z (1-t) = z (-t) := by
    rw [show 1-t = -t+1 by ring]
    exact PoincareWordRotation.z_add_one _
  rw [h]
  apply Subtype.ext
  change star (Real.fourierChar t : ℂ) = (Real.fourierChar (-t) : ℂ)
  rw [AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
  rfl
def ixFlip (u : W) : Fin u.length ≃ Fin (flip u).length := Fin.revPerm.trans (finCongr (by simp [flip]))
theorem flip_get (u : W) (i : Fin u.length) : (flip u).get (ixFlip u i) = ((u.get i).1,!(u.get i).2) := by
  have hi : (ixFlip u i).val = u.length-(i.val+1) := rfl
  simp only [flip,List.get_eq_getElem,List.getElem_map,List.getElem_reverse]
  apply congrArg (fun k : L => (k.1,!k.2))
  apply getElem_congr_idx
  omega

def reflect (u : W) : CellIso u (flip u) where
  idx := ixFlip u
  homeo := reflDisk
  name i := by rw [flip_get]
  marked i t := by
    dsimp only [mark]
    rw [refl_z,flip_get]
    have hi : ((ixFlip u i).val:ℝ) = u.length-1-i.val := by
      change ((u.length-(i.val+1):ℕ):ℝ) = _
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hp : (u.length:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
    rw [hi,show (flip u).length=u.length by simp [flip]]
    rcases hk : u.get i with ⟨k,b⟩
    cases b <;> dsimp [orient,unitInterval.symm] <;> congr 1 <;> field_simp <;> ring
  names := by
    have h : (flip u).map Prod.fst = (u.map Prod.fst).reverse := by simp [flip,List.map_map,List.map_reverse,Function.comp_def]
    rw [h]
    exact (List.reverse_perm _).symm
end CellIso
end
end PoincareFaceMoves

namespace PoincareFaceMoves
open Set PoincareDiskFusion PoincareMarkedFusion
noncomputable section
structure FamilyIso (w w' : Ws) where
  idx : Face w ≃ Face w'
  cell : ∀ i, CellIso (w.get i) (w'.get (idx i))
  names : (w.flatten.map Prod.fst).Perm (w'.flatten.map Prod.fst)

namespace FamilyIso
def ident (w : Ws) : FamilyIso w w := ⟨.refl _,fun i => .ident (w.get i),.refl _⟩
def seq {x y z : Ws} (e : FamilyIso x y) (f : FamilyIso y z) : FamilyIso x z :=
  ⟨e.idx.trans f.idx,fun i => (e.cell i).seq (f.cell _),e.names.trans f.names⟩

def extend {n m : ℕ} (e : Fin n ≃ Fin m) : Fin (n+1) ≃ Fin (m+1) where
  toFun := Fin.cases 0 (fun i => (e i).succ)
  invFun := Fin.cases 0 (fun i => (e.symm i).succ)
  left_inv i := by induction i using Fin.cases <;> simp
  right_inv i := by induction i using Fin.cases <;> simp

def cons {u v : W} {w w' : Ws} (a : CellIso u v) (f : FamilyIso w w') : FamilyIso (u::w) (v::w') where
  idx := extend f.idx
  cell := by
    intro i
    induction i using Fin.cases with
    | zero => exact a
    | succ i => exact f.cell i
  names := by simpa using a.names.append f.names

def swapIx (n : ℕ) : Fin (n+2) ≃ Fin (n+2) :=
  Equiv.swap 0 (0:Fin (n+1)).succ
def swap (u v : W) (w : Ws) : FamilyIso (u::v::w) (v::u::w) where
  idx := swapIx _
  cell := by
    intro i
    induction i using Fin.cases with
    | zero =>
      rw [show swapIx w.length 0 = (0:Fin (w.length+1)).succ from Equiv.swap_apply_left ..]
      exact CellIso.ident _
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        rw [show swapIx w.length (0:Fin (w.length+1)).succ = 0 from Equiv.swap_apply_right ..]
        exact CellIso.ident _
      | succ i =>
        rw [show swapIx w.length i.succ.succ = i.succ.succ from Equiv.swap_apply_of_ne_of_ne (by simp) (fun hh => Fin.succ_ne_zero i (Fin.succ_injective _ hh))]
        exact CellIso.ident _
  names := by simpa [List.append_assoc] using (List.perm_append_comm (l₁:=u.map Prod.fst) (l₂:=v.map Prod.fst)).append_right (w.flatten.map Prod.fst)

theorem ofPerm {u v : Ws} (p : u.Perm v) : Nonempty (FamilyIso u v) := by
  induction p with
  | nil => exact ⟨ident _⟩
  | cons a _ h => exact h.map (cons (.ident a))
  | swap a b _ => exact ⟨swap b a _⟩
  | trans _ _ ha hb => exact ⟨ha.some.seq hb.some⟩

variable {w w' : Ws} (E : FamilyIso w w')
def occ : Occ w ≃ Occ w' := Equiv.sigmaCongr E.idx (fun i => (E.cell i).idx)
def pre : X w ≃ₜ X w' where
  toFun x := (E.idx x.1,(E.cell x.1).homeo x.2)
  invFun y := (E.idx.symm y.1,(E.cell (E.idx.symm y.1)).homeo.symm y.2)
  left_inv x := by
    obtain ⟨f,x⟩ := x
    change (E.idx.symm (E.idx f),(E.cell (E.idx.symm (E.idx f))).homeo.symm ((E.cell f).homeo x)) = _
    rw [Equiv.symm_apply_apply,Homeomorph.symm_apply_apply]
  right_inv y := by simp
  continuous_toFun := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    change Continuous (fun d : D => (E.idx i,(E.cell i).homeo d))
    exact (continuous_const (y:=E.idx i)).prodMk (E.cell i).homeo.continuous
  continuous_invFun := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    change Continuous (fun d : D => (E.idx.symm i,(E.cell (E.idx.symm i)).homeo.symm d))
    exact (continuous_const (y:=E.idx.symm i)).prodMk (E.cell (E.idx.symm i)).homeo.symm.continuous

theorem pre_edge (o : Occ w) (t : I) : E.pre (edge o t) = edge (E.occ o) t := by
  refine Prod.ext ?_ ?_
  · rfl
  · exact (E.cell o.1).marked o.2 t
theorem occ_name (o : Occ w) : (lab o).1 = (lab (E.occ o)).1 := (E.cell o.1).name o.2

def space : Quot (Raw w) ≃ₜ Quot (Raw w') :=
  ((Homeomorph.Quot.congrRight (raw_iff w)).trans (Homeomorph.Quot.congr E.pre (rX:=Gen w) (rY:=Gen w') (by
    intro x y
    constructor
    · rintro ⟨o,p,hd,hl,t,rfl,rfl⟩
      exact ⟨E.occ o,E.occ p,E.occ.injective.ne hd,(E.occ_name o).symm.trans (hl.trans (E.occ_name p)),t,E.pre_edge o t,E.pre_edge p t⟩
    · rintro ⟨o,p,hd,hl,t,hx,hy⟩
      obtain ⟨i,rfl⟩ := E.occ.surjective o
      obtain ⟨j,rfl⟩ := E.occ.surjective p
      exact ⟨i,j,fun h => hd (congrArg E.occ h),(E.occ_name i).trans (hl.trans (E.occ_name j).symm),t,
        E.pre.injective (hx.trans (E.pre_edge i t).symm),E.pre.injective (hy.trans (E.pre_edge j t).symm)⟩))).trans
    (Homeomorph.Quot.congrRight (fun x y => (raw_iff w' x y).symm))

def Adj (w : Ws) (f g : Face w) := ∃ e a b, (e,a)∈w.get f ∧ (e,b)∈w.get g
def Valid (w : Ws) := w ≠ [] ∧ (∀ u ∈ w, 3 ≤ u.length) ∧
  (∀ e, (w.flatten.filter (fun k => k.1==e)).length ≤ 2) ∧ ∀ i j, Relation.ReflTransGen (Adj w) i j
include E in
theorem lengths : w.length = w'.length := by simpa only [Fintype.card_fin] using Fintype.card_congr E.idx
include E in
theorem valid (h : Valid w) : Valid w' := by
  obtain ⟨hne,hsize,hcap,hd⟩ := h
  have ha (f : Face w) {n : ℕ} {b : Bool} (hm : (n,b)∈w.get f) :
      ∃ c, (n,c)∈w'.get (E.idx f) := by
    obtain ⟨i,hi⟩ := List.get_of_mem hm
    have h := (E.cell f).name i
    rw [hi] at h
    let k := (w'.get (E.idx f)).get ((E.cell f).idx i)
    exact ⟨k.2,by rw [show n=k.1 from h]; exact List.get_mem _ _⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    have := E.lengths
    simp [h] at this
    exact hne this
  · intro v hv
    obtain ⟨j,rfl⟩ := List.get_of_mem hv
    obtain ⟨i,rfl⟩ := E.idx.surjective j
    have he := Fintype.card_congr (E.cell i).idx
    simp only [Fintype.card_fin] at he
    exact he ▸ hsize _ (List.get_mem _ i)
  · intro e
    have he := E.names.countP_eq (fun k => k==e)
    simp only [List.countP_map] at he
    simp only [List.countP_eq_length_filter,Function.comp_def] at he
    exact he ▸ hcap e
  · intro i j
    obtain ⟨i,rfl⟩ := E.idx.surjective i
    obtain ⟨j,rfl⟩ := E.idx.surjective j
    apply (hd i j).lift E.idx
    rintro f g ⟨n,a,b,hf,hg⟩
    obtain ⟨a,hfa⟩ := ha f hf
    obtain ⟨b,hb⟩ := ha g hg
    exact ⟨n,a,b,hfa,hb⟩
end FamilyIso
end
end PoincareFaceMoves

namespace PoincareFaceMoves
open Set PoincareDiskFusion PoincareMarkedFusion
noncomputable section
open FamilyIso

theorem displaySign (w : W) (e : ℕ) (b sign : Bool) (hm : (e,b)∈w) :
    ∃ v : W, Nonempty (CellIso w v) ∧ (e,sign)∈v := by
  by_cases eq : b=sign
  · exact ⟨w,⟨.ident w⟩,eq ▸ hm⟩
  · refine ⟨CellIso.flip w,⟨.reflect w⟩,List.mem_map.mpr ?_⟩
    refine ⟨(e,b),by simpa using hm,?_⟩
    cases b <;> cases sign <;> simp_all

theorem displayLast (w : W) (e : ℕ) (b : Bool) (h : (e,b)∈w) :
    ∃ u : W, Nonempty (CellIso w (u++[(e,true)])) := by
  obtain ⟨v,⟨iso⟩,hv⟩ := displaySign w e b true h
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hv
  have rot := CellIso.cycle (l++[(e,true)]) r
  rw [List.append_assoc,List.singleton_append] at rot
  exact ⟨r++l,⟨by simpa only [List.append_assoc] using iso.seq rot⟩⟩
theorem displayFirst (w : W) (e : ℕ) (b : Bool) (h : (e,b)∈w) :
    ∃ u : W, Nonempty (CellIso w ((e,false)::u)) := by
  obtain ⟨v,⟨iso⟩,hv⟩ := displaySign w e b false h
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hv
  exact ⟨r++l,⟨iso.seq (CellIso.cycle l ((e,false)::r))⟩⟩

theorem chooseEdge (w : Ws) (hc : ∀ i j, Relation.ReflTransGen (Adj w) i j) (hn : 1<w.length) :
    ∃ i j : Face w, i≠j ∧ Adj w i j := by
  by_contra! h
  have eq (i j : Face w) : i=j := by
    have hg := hc i j
    induction hg with
    | refl => rfl
    | tail hp step ih =>
      exact ih.trans (by by_contra no; exact h _ _ no step)
  have neq := eq ⟨0,by omega⟩ ⟨1,hn⟩
  exact Nat.zero_ne_one (congrArg Fin.val neq)

theorem bringPair (w : Ws) (i j : Face w) (hd : i≠j) :
    ∃ rest, w.Perm ((w.get i)::(w.get j)::rest) := by
  induction w with
  | nil => exact Fin.elim0 i
  | cons u w ih =>
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (hd rfl).elim
      | succ j =>
        exact ⟨w.eraseIdx j.val, (List.getElem_cons_eraseIdx_perm j.isLt).symm.cons u⟩
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        exact ⟨w.eraseIdx i.val,((List.getElem_cons_eraseIdx_perm i.isLt).symm.cons u).trans (.swap _ _ _)⟩
      | succ j =>
        obtain ⟨r,hr⟩ := ih i j (fun he => hd (congrArg Fin.succ he))
        let x := w.get i
        let y := w.get j
        exact ⟨u::r,(hr.cons u).trans ((List.Perm.swap x u (y::r)).trans ((List.Perm.swap y u r).cons x))⟩

theorem exposed (w : Ws) (hw : Valid w) (hn : 1<w.length) :
    ∃ (u v : W) (e : ℕ) (rest : Ws),
      let a := (u++[(e,true)])::((e,false)::v)::rest
      a.length=w.length ∧ Valid a ∧ Nonempty (Quot (Raw w) ≃ₜ Quot (Raw a)) := by
  obtain ⟨i,j,hd,e,s,t,hs,ht⟩ := chooseEdge w hw.2.2.2 hn
  obtain ⟨rest,perm⟩ := bringPair w i j hd
  obtain ⟨p⟩ := FamilyIso.ofPerm perm
  obtain ⟨u,⟨hu⟩⟩ := displayLast _ e s hs
  obtain ⟨v,⟨hv⟩⟩ := displayFirst _ e t ht
  let f := p.seq (FamilyIso.cons hu (FamilyIso.cons hv (FamilyIso.ident rest)))
  exact ⟨u,v,e,rest,f.lengths.symm,f.valid hw,⟨f.space⟩⟩
end
end PoincareFaceMoves

namespace PoincareDualContraction
abbrev L := ℕ × Bool
abbrev W := List L
abbrev Ws := List W
abbrev F (w : Ws) := Fin w.length
def Adj (w : Ws) (f g : F w) := ∃ (e : ℕ) (a b : Bool), (e,a)∈w.get f ∧ (e,b)∈w.get g
def count (w : W) (e : ℕ) := (w.filter (fun k => k.1==e)).length
def Valid (w : Ws) := w ≠ [] ∧ (∀ u ∈ w, 3 ≤ u.length) ∧
  (∀ e, count w.flatten e ≤ 2) ∧ ∀ i j, Relation.ReflTransGen (Adj w) i j

variable (u v : W) (e : ℕ) (rest : Ws)
abbrev A := (u++[(e,true)])::((e,false)::v)::rest
abbrev B := (u++v)::rest
theorem counts (p : ℕ) :
    count (A u v e rest).flatten p = count (B u v rest).flatten p + (if e=p then 2 else 0) := by
  by_cases h:e=p <;> simp [A,B,count,List.filter_cons,h] <;> omega

def cur (f : F (A u v e rest)) : F (B u v rest) :=
  Fin.cases 0 (Fin.cases 0 Fin.succ) f
theorem cur_surj : Function.Surjective (cur u v e rest) := by
  intro i
  induction i using Fin.cases with
  | zero => exact ⟨0,rfl⟩
  | succ i => exact ⟨i.succ.succ,rfl⟩

theorem keep {f : F (A u v e rest)} {k : L} (h : k∈(A u v e rest).get f) (hke : k.1≠e) :
    k∈(B u v rest).get (cur u v e rest f) := by
  induction f using Fin.cases with
  | zero =>
    change k ∈ u++[(e,true)] at h
    change k ∈ u++v
    rcases List.mem_append.mp h with h|h
    · exact List.mem_append_left _ h
    · obtain rfl := List.mem_singleton.mp h
      exact (hke rfl).elim
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      change k∈(e,false)::v at h
      rcases List.mem_cons.mp h with rfl|h
      · exact (hke rfl).elim
      · exact List.mem_append_right _ h
    | succ i => exact h

theorem contracted (fresh : ∀ k ∈ u ++ v ++ rest.flatten, k.1≠e)
    {f : F (A u v e rest)} {b : Bool} (h : (e,b)∈(A u v e rest).get f) : cur u v e rest f = 0 := by
  induction f using Fin.cases with
  | zero => rfl
  | succ i =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      have hr : (e,b) ∈ rest.flatten := List.mem_flatten.mpr ⟨rest.get i,List.get_mem _ _,h⟩
      exact (fresh _ (List.mem_append_right _ hr) rfl).elim

theorem contract (val : Valid (A u v e rest)) :
    0<u.length ∧ 0<v.length ∧ (∀ k ∈ u ++ v ++ rest.flatten, k.1 ≠ e) ∧ Valid (B u v rest) := by
  obtain ⟨_,size,cap,conn⟩ := val
  have hs := size (u++[(e,true)]) (by simp [A])
  have ht := size ((e,false)::v) (by simp [A])
  simp only [List.length_append,List.length_cons,List.length_nil,zero_add] at hs ht
  have hfresh : ∀ k ∈ u ++ v ++ rest.flatten, k.1 ≠ e := by
    intro k hk he
    have hg : k∈(B u v rest).flatten := by simpa only [B,List.flatten_cons] using hk
    have hmem : k ∈ (B u v rest).flatten.filter (fun k => k.1==e) :=
      List.mem_filter.mpr ⟨hg,beq_iff_eq.mpr he⟩
    have hp := List.length_pos_of_mem hmem
    change 0<count (B u v rest).flatten e at hp
    have ht := cap e
    rw [counts,if_pos rfl] at ht
    omega
  refine ⟨by omega,by omega,hfresh,List.cons_ne_nil _ _,?_,?_,?_⟩
  · intro w hw
    rcases List.mem_cons.mp hw with rfl|hr
    · simp
      omega
    · exact size _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  · intro p
    have h := cap p
    rw [counts] at h
    omega
  · have adj {f g : F (A u v e rest)} (edge : Adj _ f g) :
        Relation.ReflTransGen (Adj (B u v rest)) (cur u v e rest f) (cur u v e rest g) := by
      obtain ⟨p,a,b,ha,hb⟩ := edge
      by_cases hp : p=e
      · subst p
        rw [contracted u v e rest hfresh ha,contracted u v e rest hfresh hb]
      · exact .single ⟨p,a,b,keep u v e rest ha hp,keep u v e rest hb hp⟩
    intro i j
    obtain ⟨i,rfl⟩ := cur_surj u v e rest i
    obtain ⟨j,rfl⟩ := cur_surj u v e rest j
    have h := conn i j
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.trans (adj h)

end PoincareDualContraction

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 :=
  PoincarePeel.main PoincarePeel.single
    (PoincarePairStep.main (PoincareChoiceStep.main PoincareFaceMoves.exposed PoincareDualContraction.contract)
      PoincareMarkedFusion.fuse_marked)
