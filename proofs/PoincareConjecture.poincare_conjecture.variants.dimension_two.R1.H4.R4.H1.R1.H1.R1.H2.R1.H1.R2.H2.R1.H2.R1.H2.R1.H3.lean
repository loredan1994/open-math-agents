import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Radial compactification, linear on any prescribed compact set. -/

open Set Metric Topology

namespace RelativePlanarRectification

abbrev E := EuclideanSpace ℝ (Fin 2)

noncomputable def shrink (R r : ℝ) := (1 + max R r)⁻¹
noncomputable def stretch (R t : ℝ) := max (1+R) (1-t)⁻¹

theorem shrink_pos {R : ℝ} (hR : 0 ≤ R) (r : ℝ) : 0 < shrink R r := by
  unfold shrink
  have := le_max_left R r
  positivity

theorem stretch_pos {R : ℝ} (hR : 0 ≤ R) (t : ℝ) : 0 < stretch R t := by
  exact lt_of_lt_of_le (by linarith : 0 < 1+R) (le_max_left ..)

theorem shrink_lt {R r : ℝ} (hR : 0 ≤ R) : shrink R r * r < 1 := by
  have hden : 0 < 1+max R r := by have := le_max_left R r; linarith
  have := le_max_right R r
  rw [shrink,inv_mul_eq_div,div_lt_one hden]
  linarith

theorem stretch_shrink {R r : ℝ} (hR : 0 ≤ R) :
    stretch R (shrink R r * r) * shrink R r = 1 := by
  have hlin : 0 < 1+R := by linarith
  by_cases h : r ≤ R
  · rw [shrink,max_eq_left h,stretch,inv_mul_eq_div]
    have hratio : 0 < 1-r/(1+R) := by
      rw [sub_pos,div_lt_one hlin]
      linarith
    have hle : (1-r/(1+R))⁻¹ ≤ 1+R := by
      rw [inv_le_iff_one_le_mul₀ hratio,mul_sub,mul_one,mul_div_cancel₀ _ hlin.ne']
      linarith
    rw [max_eq_left hle]; field_simp
  · have hr : 0 < 1+r := by linarith
    rw [shrink,max_eq_right (by linarith),stretch,inv_mul_eq_div]
    have eq : 1-r/(1+r)=(1+r)⁻¹ := by field_simp; ring
    rw [eq,inv_inv,max_eq_right (by linarith)]
    field_simp

theorem shrink_stretch {R t : ℝ} (hR : 0 ≤ R) (ht : t < 1) :
    shrink R (stretch R t * t) * stretch R t = 1 := by
  have hlin : 0 < 1+R := by linarith
  have ht' : 0 < 1-t := by linarith
  by_cases h : (1-t)⁻¹ ≤ 1+R
  · rw [stretch,max_eq_left h,shrink]
    have h' := (inv_le_iff_one_le_mul₀ ht').mp h
    rw [max_eq_left (by nlinarith : (1+R)*t ≤ R)]
    field_simp
  · have h' : 1+R < (1-t)⁻¹ := lt_of_not_ge h
    rw [← one_div] at h'
    have h'' := (lt_div_iff₀ ht').mp h'
    rw [one_div] at h'
    rw [stretch,max_eq_right h'.le,shrink]
    have hr : R ≤ t/(1-t) := by
      apply (le_div_iff₀ ht').mpr
      nlinarith
    rw [show (1-t)⁻¹*t=t/(1-t) by rw [inv_mul_eq_div],max_eq_right hr]
    have eq : 1+t/(1-t)=(1-t)⁻¹ := by field_simp; ring
    rw [eq,inv_inv]; field_simp

end RelativePlanarRectification
open Set Metric Topology

namespace RelativePlanarRectification
noncomputable section

def Model (b : Bool) := {p : E | b = true → 0 ≤ p 0}
def Disk (b : Bool) := if b then {p ∈ ball (0:E) 1 | 0 ≤ p 0} else ball (0:E) 1

theorem mem_disk (b : Bool) (p : E) : p ∈ Disk b ↔ ‖p‖<1 ∧ p ∈ Model b := by
  cases b <;> simp [Disk,Model,Metric.mem_ball]

theorem smul_mem {b : Bool} {p : E} (hp : p ∈ Model b) {c : ℝ} (hc : 0 ≤ c) :
    c • p ∈ Model b := by
  intro hb
  exact mul_nonneg hc (hp hb)

def toDisk (b : Bool) (R : ℝ) (hR : 0 ≤ R) (p : Model b) : Disk b :=
  ⟨shrink R ‖p.1‖ • p.1,(mem_disk _ _).mpr ⟨by
    rw [norm_smul,Real.norm_of_nonneg (shrink_pos hR _).le]
    exact shrink_lt hR,smul_mem p.2 (shrink_pos hR _).le⟩⟩

def toModel (b : Bool) (R : ℝ) (hR : 0 ≤ R) (p : Disk b) : Model b :=
  ⟨stretch R ‖p.1‖ • p.1,smul_mem ((mem_disk _ _).mp p.2).2 (stretch_pos hR _).le⟩

def radial (b : Bool) (R : ℝ) (hR : 0 ≤ R) : Model b ≃ₜ Disk b where
  toFun := toDisk b R hR
  invFun := toModel b R hR
  left_inv p := by
    apply Subtype.ext
    change stretch R ‖shrink R ‖p.1‖ • p.1‖ • shrink R ‖p.1‖ • p.1 = p.1
    rw [norm_smul,Real.norm_of_nonneg (shrink_pos hR _).le,smul_smul,stretch_shrink hR,one_smul]
  right_inv p := by
    apply Subtype.ext
    change shrink R ‖stretch R ‖p.1‖ • p.1‖ • stretch R ‖p.1‖ • p.1 = p.1
    rw [norm_smul,Real.norm_of_nonneg (stretch_pos hR _).le,smul_smul,shrink_stretch hR ((mem_disk _ _).mp p.2).1,one_smul]
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hc : Continuous (fun p : Model b => shrink R ‖p.1‖) := by
      unfold shrink
      apply Continuous.inv₀ (continuous_const.add (continuous_const.max continuous_subtype_val.norm))
      intro p
      have := le_max_left R ‖p.1‖
      change 1+max R ‖p.1‖ ≠ 0
      linarith
    exact hc.smul continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    have hc : Continuous (fun p : Disk b => stretch R ‖p.1‖) := by
      unfold stretch
      apply Continuous.max continuous_const
      apply Continuous.inv₀ (continuous_const.sub continuous_subtype_val.norm)
      intro p 
      have := ((mem_disk _ _).mp p.2).1
      change 1-‖p.1‖ ≠ 0
      linarith
    exact hc.smul continuous_subtype_val

theorem radial_on {b : Bool} {R : ℝ} (hR : 0 ≤ R) (p : Model b) (hp : ‖p.1‖ ≤ R) :
    ((radial b R hR p).1 : E) = (1+R)⁻¹ • p.1 := by
  change shrink R ‖p.1‖ • p.1 = _
  rw [shrink,max_eq_left hp]

theorem radial_axis {b : Bool} {R : ℝ} (hR : 0 ≤ R) (p : Model b) :
    (radial b R hR p).1 0 = 0 ↔ p.1 0 = 0 := by
  change shrink R ‖p.1‖ * p.1 0 = 0 ↔ _
  simp [(shrink_pos hR _).ne']

end
end RelativePlanarRectification
open Set Metric
namespace RelativePlanarRectification
theorem compact_radial (b : Bool) (K : Set E) (hK : IsCompact K) :
    ∃ (e : Model b ≃ₜ Disk b) (c : ℝ), 0<c ∧ (∀ p, (e p).1 0=0 ↔ p.1 0=0) ∧
      ∀ p : Model b, p.1 ∈ K → (e p).1 = c • p.1 := by
  obtain ⟨r,hr⟩ := hK.isBounded.subset_closedBall 0
  let R := max r 0
  have hR : 0 ≤ R := le_max_right ..
  refine ⟨radial b R hR,(1+R)⁻¹,by positivity,radial_axis hR,?_⟩
  intro p hp
  apply radial_on hR
  exact (show ‖p.1‖ ≤ r by simpa using hr hp).trans (le_max_left ..)
end RelativePlanarRectification

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1.H3 := RelativePlanarRectification.compact_radial
