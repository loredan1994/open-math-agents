import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Folding two sides of a triangle

For radial coordinate r and transverse coordinate u between zero and r, the map wraps
the interval from zero to r around the circle of radius r. The only doubled values are
on the radial seam. The base of the triangle parametrizes the entire boundary circle.
-/
namespace PoincareTriangleFold
noncomputable section
open Set Metric Complex Filter
open scoped Topology

abbrev I := Icc (0 : ℝ) 1
abbrev Triangle := {x : I × I // x.2 ≤ x.1}
abbrev Disk := Metric.closedBall (0 : ℂ) 1
def radius (x : Triangle) : ℝ := x.1.1
def transverse (x : Triangle) : ℝ := x.1.2

theorem ranges (x : Triangle) :
    0 ≤ transverse x ∧ transverse x ≤ radius x ∧ radius x ≤ 1 :=
  ⟨x.1.2.2.1,x.2,x.1.1.2.2⟩

def polar (x : Triangle) : ℂ :=
  (radius x : ℂ) * (Real.fourierChar (transverse x / radius x) : ℂ)

theorem norm_polar (x : Triangle) : ‖polar x‖ = radius x := by
  rw [polar, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ radius x from x.1.1.2.1)]

theorem continuous_polar : Continuous polar := by
  have hr : Continuous radius := continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hu : Continuous transverse := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  rw [continuous_iff_continuousAt]
  intro a
  by_cases h : radius a = 0
  · have hz : polar a = 0 := by simp [polar,h]
    change Tendsto polar (𝓝 a) (𝓝 (polar a))
    rw [hz, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_polar]
    rw [← h]
    exact hr.continuousAt.tendsto
  · exact (Complex.continuous_ofReal.comp hr).continuousAt.mul
      ((continuous_subtype_val.comp Real.continuous_fourierChar).continuousAt.comp
        (hu.continuousAt.div hr.continuousAt h))

def fold (x : Triangle) : Disk := ⟨polar x, by
  rw [Metric.mem_closedBall,dist_zero_right,norm_polar]
  exact (ranges x).2.2⟩

def seam (x y : Triangle) : Prop :=
  radius x = radius y ∧ transverse x = 0 ∧ transverse y = radius y

theorem exp_unit {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (h : Real.fourierChar a = Real.fourierChar b) :
    a = b ∨ (a = 0 ∧ b = 1) ∨ (b = 0 ∧ a = 1) := by
  simp only [Real.fourierChar_apply', Circle.exp_eq_exp] at h
  obtain ⟨k,hk⟩ := h
  have h' : a = b + (k : ℝ) := by
    nlinarith [Real.pi_pos]
  have hb1 : (-1 : ℤ) ≤ k := by exact_mod_cast (by linarith [ha.1,hb.2] : (-1 : ℝ) ≤ k)
  have hb2 : k ≤ (1 : ℤ) := by exact_mod_cast (by linarith [ha.2,hb.1] : (k : ℝ) ≤ 1)
  interval_cases k <;> norm_num at h' <;> rcases ha with ⟨ha,ha'⟩ <;> rcases hb with ⟨hb,hb'⟩
  · exact Or.inr (Or.inl ⟨by linarith,by linarith⟩)
  · exact Or.inl h'
  · exact Or.inr (Or.inr ⟨by linarith,by linarith⟩)

theorem fold_eq_of_seam {x y : Triangle} (h : seam x y) : fold x = fold y := by
  rcases h with ⟨hr,hx,hy⟩
  apply Subtype.ext
  change (radius x : ℂ) * (Real.fourierChar (transverse x / radius x) : ℂ) =
    (radius y : ℂ) * (Real.fourierChar (transverse y / radius y) : ℂ)
  rw [hr,hx,hy,zero_div]
  by_cases hh : radius y = 0
  · simp [hh]
  · simp [hh,Real.fourierChar_apply',Circle.exp_two_pi]

theorem triangle_ext {x y : Triangle} (hr : radius x = radius y)
    (hu : transverse x = transverse y) : x = y :=
  Subtype.ext (Prod.ext (Subtype.ext hr) (Subtype.ext hu))

theorem fold_fiber {x y : Triangle} (h : fold x = fold y) :
    x = y ∨ seam x y ∨ seam y x := by
  have hv : polar x = polar y := congrArg Subtype.val h
  have hr : radius x = radius y := by simpa only [norm_polar] using congrArg norm hv
  obtain ⟨hx,hxr,_⟩ := ranges x
  obtain ⟨hy,hyr,_⟩ := ranges y
  by_cases hz : radius y = 0
  · exact Or.inl (triangle_ext hr (by linarith))
  · have hp : 0 < radius y := by positivity [y.1.1.2.1]
    have hm : (radius y : ℂ) ≠ 0 := by exact_mod_cast hz
    dsimp [polar] at hv
    rw [hr] at hv
    have he := Circle.coe_inj.mp (mul_left_cancel₀ hm hv)
    rw [hr] at hxr
    rcases exp_unit ⟨div_nonneg hx hp.le,(div_le_one hp).mpr hxr⟩
      ⟨div_nonneg hy hp.le,(div_le_one hp).mpr hyr⟩ he with heq|hh|hh
    · exact Or.inl (triangle_ext hr ((div_left_inj' hz).mp heq))
    · exact Or.inr (Or.inl ⟨hr,(div_eq_zero_iff.mp hh.1).resolve_right hz,(div_eq_one_iff_eq hz).mp hh.2⟩)
    · exact Or.inr (Or.inr ⟨hr.symm,(div_eq_zero_iff.mp hh.1).resolve_right hz,
        (by rw [hr]; exact (div_eq_one_iff_eq hz).mp hh.2)⟩)

theorem fold_surjective : Function.Surjective fold := by
  intro z
  have hz : ‖z.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using z.2
  by_cases hz0 : z.val = 0
  · exact ⟨⟨(0,0),le_rfl⟩,Subtype.ext (by simp [fold,polar,radius,transverse,hz0])⟩
  have hr : 0 < ‖z.val‖ := norm_pos_iff.mpr hz0
  let c : Circle := ⟨z.val / (‖z.val‖ : ℂ),mem_sphere_zero_iff_norm.mpr (by simp [hr.ne'])⟩
  obtain ⟨θ,hθ,he⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos c.val.arg
  let t : ℝ := θ / (2 * Real.pi)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hθ.1 Real.two_pi_pos.le,(div_le_one Real.two_pi_pos).mpr hθ.2.le⟩
  have he' : Real.fourierChar t = c := by
    rw [Real.fourierChar_apply',show 2*Real.pi*t = θ by dsimp [t]; field_simp]
    exact he.symm.trans (Circle.exp_arg c)
  let r : I := ⟨‖z.val‖,hr.le,hz⟩
  let u : I := ⟨t*‖z.val‖,mul_nonneg ht.1 hr.le,by nlinarith [ht.2,mul_le_mul_of_nonneg_right ht.2 hr.le]⟩
  let x : Triangle := ⟨(r,u), by change t*‖z.val‖ ≤ ‖z.val‖; nlinarith [mul_le_mul_of_nonneg_right ht.2 hr.le]⟩
  refine ⟨x,Subtype.ext ?_⟩
  change (‖z.val‖ : ℂ) * (Real.fourierChar ((t*‖z.val‖)/‖z.val‖) : ℂ) = z.val
  rw [mul_div_cancel_right₀ _ hr.ne', he']
  change (‖z.val‖ : ℂ) * (z.val / (‖z.val‖ : ℂ)) = z.val
  field_simp [hr.ne']

def outer (t : I) : Triangle := ⟨(1,t),t.2.2⟩

theorem fold_disk :
    ∃ h : Quot seam ≃ₜ Disk,
      ∀ t : I, (h (Quot.mk seam (outer t))).val = (Real.fourierChar t : ℂ) := by
  let : CompactSpace Triangle := isCompact_iff_compactSpace.mp <|
    (isClosed_le (continuous_subtype_val.comp continuous_snd) (continuous_subtype_val.comp continuous_fst)).isCompact
  let f : Quot seam → Disk := Quot.lift fold (fun _ _ h => fold_eq_of_seam h)
  have hi : Function.Injective f := by
    rintro ⟨x⟩ ⟨y⟩ h
    rcases fold_fiber h with rfl|xy|yx
    · rfl
    · exact Quot.sound xy
    · exact (Quot.sound yx).symm
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨x,h⟩ := fold_surjective z
    exact ⟨Quot.mk _ x,h⟩
  let e := Equiv.ofBijective f ⟨hi,hs⟩
  have hc : Continuous f := continuous_quot_lift _ (continuous_polar.subtype_mk _)
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hc,?_⟩
  intro t
  change (1 : ℂ) * (Real.fourierChar ((t:ℝ)/1) : ℂ) = _
  simp

end
end PoincareTriangleFold

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H2_R1.H1 :=
  PoincareTriangleFold.fold_disk
