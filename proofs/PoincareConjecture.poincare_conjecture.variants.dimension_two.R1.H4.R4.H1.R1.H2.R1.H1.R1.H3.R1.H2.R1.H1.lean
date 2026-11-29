import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-!
# Bound the number of triangular pages in a surface
Adapted from mccorvie/classification-of-surfaces at e3c7230fe78d7b056a415d9ecae6f77887046b32.
Copyright (c) 2026 ClassificationOfSurfaces contributors. Licensed under Apache-2.0.
-/

/- ClassificationOfSurfaces.Moise.GeometricTriangulation -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
def GeometricRealization (V : Type*) [Fintype V] (F : Finset (Finset V)) : Set (V → ℝ) :=
  {x | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0}
namespace GeometricFace
variable {V : Type*} [Fintype V] [DecidableEq V]
end GeometricFace
namespace GeometricRealization
variable {V : Type*} [Fintype V] {F : Finset (Finset V)}
end GeometricRealization
namespace TriangleFamily
variable {Vertex : Type*} [DecidableEq Vertex]
section Geometric
variable [Fintype Vertex]
end Geometric
end TriangleFamily
namespace GeometricTriangulation
end GeometricTriangulation
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.PlaneComplex -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
abbrev Plane : Type :=
  EuclideanSpace ℝ (Fin 2)
namespace TriangleMesh
variable (M : TriangleMesh)
end TriangleMesh
namespace PlaneComplex
variable (K : PlaneComplex)
end PlaneComplex
namespace TriangleMesh
variable (M : TriangleMesh)
end TriangleMesh
namespace PlaneComplex
variable (K : PlaneComplex)
end PlaneComplex
namespace IsAffineOn
end IsAffineOn
namespace IsPLOn
end IsPLOn
namespace PlaneComplex
variable (K : PlaneComplex)
end PlaneComplex
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.NoRetraction -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
open scoped Pointwise unitInterval
abbrev ClosedUnitDisk := Metric.closedBall (0 : ℂ) 1
def circleToClosedUnitDisk (z : Circle) : ClosedUnitDisk :=
  ⟨z, by
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Circle.norm_coe]⟩
theorem continuous_circleToClosedUnitDisk : Continuous circleToClosedUnitDisk := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val
theorem no_retraction_closedUnitDisk :
    ¬ ∃ r : ClosedUnitDisk → Circle,
      Continuous r ∧ ∀ z : Circle, r (circleToClosedUnitDisk z) = z := by
  rintro ⟨r, hr, hretract⟩
  letI : ContractibleSpace ClosedUnitDisk :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  letI : LocallyPathConnectedSpace ClosedUnitDisk :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let f : C(ClosedUnitDisk, Circle) := ⟨r, hr⟩
  let center : ClosedUnitDisk := ⟨0, by simp⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (f center)
  obtain ⟨F, hF, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f center e₀ he₀
  have hFlifts : Circle.exp ∘ F = f := hF.2
  let γ : C(I, Circle) :=
    ⟨fun t => Circle.exp (2 * Real.pi * (t : ℝ)), by fun_prop⟩
  let Γ : C(I, ℝ) :=
    ⟨fun t => F (circleToClosedUnitDisk (γ t)),
      F.continuous.comp (continuous_circleToClosedUnitDisk.comp γ.continuous)⟩
  let Λ : C(I, ℝ) :=
    ⟨fun t => Γ 0 + 2 * Real.pi * (t : ℝ), by fun_prop⟩
  have hΓlift : Circle.exp ∘ Γ = γ := by
    funext t
    change Circle.exp (F (circleToClosedUnitDisk (γ t))) = γ t
    rw [show Circle.exp (F (circleToClosedUnitDisk (γ t))) =
      f (circleToClosedUnitDisk (γ t)) by exact congrFun hFlifts _]
    exact hretract (γ t)
  have hΛlift : Circle.exp ∘ Λ = γ := by
    funext t
    change Circle.exp (Γ 0 + 2 * Real.pi * (t : ℝ)) =
      Circle.exp (2 * Real.pi * (t : ℝ))
    rw [Circle.exp_add]
    have hΓ0 : Circle.exp (Γ 0) = 1 := by
      have h := congrFun hΓlift 0
      simpa [γ] using h
    rw [hΓ0, one_mul]
  have hΓ0 : Γ 0 = Λ 0 := by simp [Λ]
  have hΓeq : Γ = Circle.isCoveringMap_exp.liftPath γ (Γ 0) (by
      simpa using (congrFun hΓlift 0).symm) :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' (by
      simpa using (congrFun hΓlift 0).symm)).mpr ⟨hΓlift, rfl⟩
  have hΛeq : Λ = Circle.isCoveringMap_exp.liftPath γ (Γ 0) (by
      simpa using (congrFun hΓlift 0).symm) :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' (by
      simpa using (congrFun hΓlift 0).symm)).mpr ⟨hΛlift, hΓ0.symm⟩
  have hend : Γ 1 = Λ 1 := by rw [hΓeq, hΛeq]
  have hloop : Γ 1 = Γ 0 := by
    change F (circleToClosedUnitDisk (γ 1)) = F (circleToClosedUnitDisk (γ 0))
    congr 2
    apply Subtype.ext
    simp [γ]
  rw [hloop] at hend
  have hend' : Γ 0 = Γ 0 + 2 * Real.pi := by simp [Λ] at hend
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  apply hpi
  linarith
noncomputable abbrev planeComplexIsometry : Plane ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm
noncomputable def circleToPlaneClosedUnitBall (z : Circle) : Metric.closedBall (0 : Plane) 1 :=
  ⟨planeComplexIsometry.symm z, by
    rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map, Circle.norm_coe]⟩
noncomputable def planeUnitSphereToCircle (x : Metric.sphere (0 : Plane) 1) : Circle :=
  ⟨planeComplexIsometry x, by
    exact show planeComplexIsometry (x : Plane) ∈ Metric.sphere (0 : ℂ) 1 from
      mem_sphere_zero_iff_norm.mpr (by
        rw [LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp x.2)⟩
@[simp] theorem planeUnitSphereToCircle_circleToPlaneClosedUnitBall (z : Circle) :
    planeUnitSphereToCircle
      ⟨(circleToPlaneClosedUnitBall z : Plane), by
        rw [mem_sphere_zero_iff_norm]
        change ‖planeComplexIsometry.symm (z : ℂ)‖ = 1
        rw [LinearIsometryEquiv.norm_map, Circle.norm_coe]⟩ = z := by
  apply Subtype.ext
  exact planeComplexIsometry.apply_symm_apply z
theorem continuous_planeUnitSphereToCircle : Continuous planeUnitSphereToCircle := by
  apply Continuous.subtype_mk
  exact planeComplexIsometry.continuous.comp continuous_subtype_val
noncomputable def complexDiskToPlaneClosedUnitBall
    (z : ClosedUnitDisk) : Metric.closedBall (0 : Plane) 1 :=
  ⟨planeComplexIsometry.symm z.1, by
    rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
    simpa [dist_zero_right] using Metric.mem_closedBall.mp z.2⟩
theorem continuous_complexDiskToPlaneClosedUnitBall :
    Continuous complexDiskToPlaneClosedUnitBall := by
  apply Continuous.subtype_mk
  exact planeComplexIsometry.symm.continuous.comp continuous_subtype_val
theorem no_retraction_planeClosedUnitBall :
    ¬ ∃ r : Metric.closedBall (0 : Plane) 1 → Metric.sphere (0 : Plane) 1,
      Continuous r ∧
        ∀ z : Metric.sphere (0 : Plane) 1,
          r ⟨z.1, Metric.mem_closedBall.mpr z.2.le⟩ = z := by
  rintro ⟨r, hr, hretract⟩
  apply no_retraction_closedUnitDisk
  let r' : ClosedUnitDisk → Circle := fun z =>
    planeUnitSphereToCircle (r (complexDiskToPlaneClosedUnitBall z))
  refine ⟨r', ?_, ?_⟩
  · exact continuous_planeUnitSphereToCircle.comp
      (hr.comp continuous_complexDiskToPlaneClosedUnitBall)
  · intro z
    let zp : Metric.sphere (0 : Plane) 1 :=
      ⟨planeComplexIsometry.symm z, by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, Circle.norm_coe]⟩
    change planeUnitSphereToCircle (r ⟨zp.1, Metric.mem_closedBall.mpr zp.2.le⟩) = z
    rw [hretract zp]
    exact planeUnitSphereToCircle_circleToPlaneClosedUnitBall z
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Topology.InvarianceOfDomain -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces.InvarianceOfDomain
open MeasureTheory Metric Set ContinuousLinearMap LinearMap Topology Polynomial
variable {E} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (E) in
class BrouwerFixedPoint : Prop where
  brouwer_fixed_point (f : (closedBall (0 : E) 1) → (closedBall 0 1))
    (hf : Continuous f) : ∃ x, f x = x
theorem differentiable_approx_of_continuous {δ : ℝ} (hδ : 0 < δ) {U : Set E}
    (hUcompact : IsCompact U) (G : E → E) (hG_cont : Continuous G) [Nontrivial E] :
    ∃ (P : C(E, E)), Differentiable ℝ P ∧ ∀ y ∈ U, ‖P y - G y‖ < δ := by
  let basis := stdOrthonormalBasis ℝ E
  let n := Module.finrank ℝ E
  let coord (i : Fin n) : C(E, ℝ) :=
    { toFun := fun x => basis.toBasis.equivFunL x i
      continuous_toFun := by fun_prop}
  have hcoord_diff (i : Fin n) : Differentiable ℝ (coord i) :=
    ((ContinuousLinearMap.proj i).comp
    (basis.toBasis.equivFunL : E →L[ℝ] (Fin n → ℝ))).differentiable
  let generator : Set C(E, ℝ) := Set.range coord
  have hgen_diff : ∀ f ∈ generator, Differentiable ℝ f := by
    rintro _ ⟨i, rfl⟩
    exact hcoord_diff i
  let A : Subalgebra ℝ C(E, ℝ) := Algebra.adjoin ℝ generator
  have hA_diff : ∀ f ∈ A, Differentiable ℝ f := by
    let D : Subalgebra ℝ C(E, ℝ) :=
      { carrier := {f | Differentiable ℝ f}
        zero_mem' := differentiable_const 0
        one_mem' := differentiable_const 1
        add_mem' := fun hf hg => hf.add hg
        mul_mem' := fun hf hg => hf.mul hg
        algebraMap_mem' := fun r => differentiable_const r }
    have hA_sub : A ≤ D := Algebra.adjoin_le hgen_diff
    exact fun f hf => hA_sub hf
  have hAsep : A.SeparatesPoints := by
    intro x y hxy
    have hequiv: basis.toBasis.equivFunL x ≠ basis.toBasis.equivFunL y := by simpa
    obtain ⟨i, hi⟩ : ∃ i : (Fin n), basis.toBasis.equivFunL x i ≠ basis.toBasis.equivFunL y i := by
      contrapose! hequiv
      ext i
      exact (hequiv i)
    have hf_mem : coord i ∈ A := Algebra.subset_adjoin (Set.mem_range_self i)
    exact ⟨coord i, Set.mem_image_of_mem (fun f ↦ f.1) hf_mem, hi⟩
  let G_i (i : Fin n) : C(E, ℝ) :=
    {toFun := fun y => basis.toBasis.equivFunL (G y) i, continuous_toFun := by fun_prop}
  let coordEquiv := basis.toBasis.equivFunL
  have hpos_symm : 0 < ‖(coordEquiv.symm : ((Fin n) → ℝ) →L[ℝ] E)‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h_eq => ?_
    let w : Fin n → ℝ := fun _ => 1
    have hw : w ≠ 0 := by
      haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp Module.finrank_pos
      obtain ⟨i⟩ := (inferInstance : Nonempty (Fin n))
      intro h
      have : w i = 0 := congr_fun h i
      linarith
    have hw0 : (coordEquiv.symm : (Fin n → ℝ) →L[ℝ] E) w = 0 := by
      rw [norm_eq_zero.1 h_eq.symm]
      rfl
    have hfalse : coordEquiv (coordEquiv.symm w) = coordEquiv 0 := congrArg coordEquiv hw0
    rw [coordEquiv.apply_symm_apply w, map_zero] at hfalse
    exact hw hfalse
  let C := ‖(coordEquiv.symm : (Fin n → ℝ) →L[ℝ] E)‖
  let ε' := δ / (2 * C)
  have hε' : 0 < ε' := div_pos (hδ) (mul_pos zero_lt_two hpos_symm)
  have approx (i : Fin n) :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    hAsep (G_i i) hUcompact hε'
  choose p_i hp_i using approx
  let P : C(E, E) :=
    { toFun := fun y => basis.toBasis.equivFunL.symm (fun i => (p_i i : C(E, ℝ)) y),
      continuous_toFun := by fun_prop}
  have hP_bound : ∀ y ∈ U , ‖P y - G y‖ < δ := by
    intro y hy
    let v : Fin n → ℝ := fun i => (p_i i : C(E, ℝ)) y - (basis.toBasis.equivFunL (G y)) i
    have hv i : |v i| < ε' := by
      grind only [ContinuousMap.coe_mk, Real.norm_eq_abs, (hp_i i).2 y hy]
    have hnorm_v : ‖v‖ < ε' := by rw [pi_norm_lt_iff hε']; exact fun i => hv i
    have hP_eq : P y - G y = coordEquiv.symm v := by
      apply coordEquiv.injective
      rw [map_sub, coordEquiv.apply_symm_apply]
      ext i
      change
        (coordEquiv (coordEquiv.symm (fun j => (p_i j : C(E, ℝ)) y)) - coordEquiv (G y)) i =
          (fun j => (p_i j : C(E, ℝ)) y - coordEquiv (G y) j) i
      rw [coordEquiv.apply_symm_apply]
      rfl
    rw [hP_eq]
    calc
      ‖coordEquiv.symm v‖
      ≤ C * ‖v‖ := le_opNorm (coordEquiv.symm : (Fin n → ℝ) →L[ℝ] E) v
    _ < C * ε' := mul_lt_mul_of_pos_left hnorm_v hpos_symm
    _ = δ / 2 := by
        unfold ε'
        field_simp [ne_of_gt hpos_symm]
        exact div_self (ne_of_gt hpos_symm)
    _ < δ := half_lt_self hδ
  have hp_i_diff (i : Fin n) : Differentiable ℝ (p_i i) := hA_diff (p_i i) (hp_i i).1
  have hP_diff : Differentiable ℝ P :=
    (basis.toBasis.equivFunL.symm : (Fin n → ℝ) →L[ℝ] E).differentiable.comp
    (differentiable_pi.mpr hp_i_diff)
  use P
variable [BrouwerFixedPoint E]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma stability_of_zero (f : E → E) (hf_cont : ContinuousOn f (closedBall 0 1))
    (G : C(E, E)) (hG_left_inv : ∀ x ∈ closedBall 0 1, G (f x) = x)
    (Gtilde : E → E) (hGtilde_cont : ContinuousOn Gtilde (f '' closedBall 0 1))
    (hbound : ∀ y ∈ f '' closedBall 0 1, ‖G y - Gtilde y‖ ≤ 1) :
    ∃ y ∈ f '' closedBall 0 1, Gtilde y = 0 := by
  let diff_fun : E → E := fun x => x - Gtilde (f x)
  have hMapsTo : Set.MapsTo diff_fun (closedBall 0 1) (closedBall 0 1) :=
    fun x hx => by grind [mem_closedBall_zero_iff]
  have diff_fun_cont_on : ContinuousOn diff_fun (closedBall 0 1) :=
    (continuousOn_id' _).sub (hGtilde_cont.comp hf_cont (mapsTo_image f _))
  obtain ⟨x, hx⟩ := BrouwerFixedPoint.brouwer_fixed_point
    (Set.MapsTo.restrict diff_fun (closedBall 0 1) (closedBall 0 1) hMapsTo)
    (ContinuousOn.mapsToRestrict diff_fun_cont_on hMapsTo)
  have hx_eq : diff_fun (x : E) = (x : E) := congr_arg Subtype.val hx
  grind
omit [FiniteDimensional ℝ E] [BrouwerFixedPoint E] in
private theorem radialProjection_mem_sep_union_sphere (c : E) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) {s : Set E} (hc : c ∉ s) {y : E} (hy : y ∈ s) :
    c + max (epsilon / ‖y - c‖) (1 : ℝ) • (y - c) ∈
      {z ∈ s | ‖z - c‖ ≥ epsilon} ∪ sphere c epsilon := by
  by_cases h : epsilon < ‖y - c‖
  · have hyc : 0 < ‖y - c‖ := hepsilon.trans h
    grind [max_eq_right_of_lt, one_smul, add_sub_cancel, div_lt_one hyc]
  · right
    simp only [not_lt] at h
    have hy_neq_c : c ≠ y := fun hcy ↦ hc (hcy ▸ hy)
    have hleft : 1 ≤ epsilon / ‖y - c‖ :=
      (one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr hy_neq_c.symm))).mpr h
    rw [max_eq_left hleft]
    simp [norm_smul, sub_ne_zero_of_ne hy_neq_c.symm, hepsilon.le]
theorem invariance_of_domain_interior (f : E → E)
    (hf_cont : ContinuousOn f (closedBall 0 1)) (hf_inj : Set.InjOn f (closedBall 0 1))
    : f 0 ∈ interior (f ''(closedBall 0 1)) := by
  cases subsingleton_or_nontrivial E
  · have himage : f '' closedBall 0 1 = Set.univ := by
      ext y
      simp only [Set.mem_image, Set.mem_univ, iff_true]
      exact ⟨0, by simp, Subsingleton.elim _ _⟩
    rw [himage, interior_univ]; exact Set.mem_univ _
  let FEquiv := Equiv.Set.imageOfInjOn f (closedBall 0 1) hf_inj
  let FInvCmap : C(f '' closedBall 0 1, (closedBall (0 : E) 1)) :=
  ⟨FEquiv.symm,  Continuous.continuous_symm_of_equiv_compact_to_t2 (continuous_induced_rng.mpr <|
    ContinuousOn.restrict hf_cont)⟩
  have hballimageclosed : IsClosed (f '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn hf_cont).isClosed
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hballimageclosed FInvCmap
  have hG0 : G (f 0) = (0 : E) := by
    let fzero' : (f '' closedBall 0 1) := ⟨f 0, ⟨0, by simp, rfl⟩⟩
    have := congr($hG fzero')
    conv_lhs at this => simp [fzero']
    have H : (⟨f 0, ⟨0, by simp, rfl⟩⟩ : f '' closedBall 0 1) = FEquiv ⟨0, by simp⟩ :=
      Subtype.ext rfl
    simp [this, FInvCmap, fzero', H]
  let G' : C(E, E) := ⟨fun x => (G x : E), continuous_subtype_val.comp (ContinuousMap.continuous G)⟩
  have hG_eq : ∀ y (hy : y ∈ f '' closedBall 0 1), G y = FInvCmap ⟨y, hy⟩ := by
    grind [ContinuousMap.restrict_apply]
  have hG'_left_inv : ∀ x ∈ closedBall 0 1, G' (f x) = x := fun x hx =>
    (congr_arg Subtype.val (hG_eq (f x) (mem_image_of_mem f hx))).trans
    (congr_arg Subtype.val (FEquiv.symm_apply_apply ⟨x, hx⟩))
  have hStability_of_zero (Gtilde : E → E) (hGtilde : ContinuousOn Gtilde (f '' closedBall 0 1))
      (hy : ∀ y ∈ (f '' closedBall 0 1), ‖G y - Gtilde y‖ ≤ 1) :
      ∃ y ∈ f '' closedBall 0 1, Gtilde y = 0 :=
    stability_of_zero f hf_cont G' hG'_left_inv Gtilde hGtilde hy
  by_contra hnotinterior
  have hG_cont_at_f0 : ContinuousAt (fun x => (G x : E)) (f 0) := Continuous.continuousAt
    (continuous_subtype_val.comp (ContinuousMap.continuous G))
  rw [continuousAt_iff] at hG_cont_at_f0
  obtain ⟨twoε, h2εpos, h2ε1⟩ := hG_cont_at_f0 0.1 (by norm_num)
  let ε : ℝ := twoε /2
  have hε1 : ε > 0 := half_pos h2εpos
  have h2εeq : twoε = 2 * ε := by ring
  obtain ⟨c, hc1, hc2⟩ : ∃ c, dist c (f 0) < ε ∧ c ∉ f '' closedBall 0 1 := by
    rw [mem_interior] at hnotinterior
    push Not at hnotinterior
    specialize hnotinterior (ball (f 0) ε)
    simp only [isOpen_ball, mem_ball, dist_self, forall_const, imp_not_comm] at hnotinterior
    have hnotball := hnotinterior hε1
    rw [Set.not_subset] at hnotball
    obtain ⟨c, hc⟩ := hnotball
    exact ⟨c, ⟨mem_ball.mp hc.1, (Set.mem_compl_iff (f '' closedBall 0 1) c).mp hc.2⟩⟩
  have hG_small (y : E) (h : ‖y - c‖ ≤ ε) : ‖(G y : E)‖ ≤ 0.1 := by
    rw [dist_eq_norm] at hc1
    have hdist : ‖y - f 0‖ < 2 * ε := by
      have hineq := norm_add_le (y - c) (c - f 0)
      simp only [sub_add_sub_cancel] at hineq; linarith
    grind [dist_zero_right, dist_eq_norm]
  let sigma1 : Set (E) := {y ∈ f '' closedBall 0 1 | ‖y - c‖ ≥ ε}
  let sigma2 : Set (E) := sphere c ε
  let sigma := sigma1 ∪ sigma2
  have hsigma1compact : IsCompact sigma1 := by
    rw [isCompact_iff_isClosed_bounded]
    have hcompl : {y | ‖y - c‖ ≥ ε }ᶜ = ball c ε := by
      ext y; simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le, mem_ball_iff_norm]
    have hopen : IsOpen {y | ‖y - c‖ ≥ ε }ᶜ := hcompl ▸ isOpen_ball
    have himgcompact := IsCompact.image_of_continuousOn (isCompact_closedBall 0 1) hf_cont
    exact ⟨(IsClosed.and hballimageclosed ({isOpen_compl := (hopen) })), Bornology.IsBounded.subset
    (IsCompact.isBounded himgcompact) (Set.sep_subset (f '' closedBall 0 1) fun x ↦ ‖x - c‖ ≥ ε)⟩
  have hsigmacompact : IsCompact sigma := IsCompact.union hsigma1compact (isCompact_sphere c ε)
  let Phi : (E) → (E) := fun y => c + (max (ε / ‖y - c‖) (1 : ℝ)) • (y - c)
  have hPhiimg (y : E) (hy : y ∈ f '' closedBall 0 1) : Phi y ∈ sigma := by
    simpa only [Phi, sigma, sigma1, sigma2] using
      radialProjection_mem_sep_union_sphere c hε1 hc2 hy
  have hPhicont : ContinuousOn Phi (f '' closedBall 0 1) := by
    refine ContinuousOn.add continuousOn_const (ContinuousOn.smul ?_
    (ContinuousOn.sub (continuousOn_id' (f '' closedBall 0 1)) continuousOn_const))
    rw [continuousOn_iff_continuous_restrict]
    exact Continuous.max ((Continuous.div continuous_const (Continuous.norm
    (Continuous.sub continuous_subtype_val continuous_const)))
    (fun y ↦ by
      change ‖(y : E) - c‖ ≠ 0
      rw [norm_ne_zero_iff, sub_ne_zero]
      intro hyc
      exact hc2 (hyc ▸ y.property)))
      continuous_const
  have hGavoids : ∀ y ∈ sigma1, G y ≠ (0 : (E)) := by
    intro y hy
    by_contra hGeq
    have hG_inj_on_image : Set.InjOn G (f '' closedBall 0 1) := by
      intro x hx y hy h
      have hx_eq : G x = FInvCmap ⟨x, hx⟩ := by grind
      have hy_eq : G y = FInvCmap ⟨y, hy⟩ := by grind
      rw [hx_eq, hy_eq] at h
      exact congr_arg Subtype.val (FEquiv.symm.injective h)
    have hyeq : y = f 0 := by
      have hf0_image : f 0 ∈ f '' closedBall 0 1 := ⟨0, by simp, rfl⟩
      have heq : G y = G (f 0) := SetCoe.ext (Eq.trans hGeq hG0.symm)
      exact hG_inj_on_image hy.1 hf0_image heq
    rw [Set.mem_sep_iff, hyeq] at hy
    rw [dist_eq_norm, ← norm_neg, neg_sub] at hc1; linarith
  let normG : E → ℝ := fun y => ‖(G y : E)‖
  have hGconton : ContinuousOn G (f '' closedBall 0 1) := (ContinuousMap.continuous G).continuousOn
  have hgnormconton1 : ContinuousOn normG sigma1 :=
    ContinuousOn.norm (continuous_subtype_val.comp_continuousOn
    (ContinuousOn.mono hGconton (Set.sep_subset (f '' closedBall 0 1) fun x ↦ ‖x - c‖ ≥ ε)))
  obtain ⟨δ, hδ1, hδ2, hδ3⟩ : ∃ (δ : ℝ), 0 < δ ∧ δ < 0.1 ∧ ∀ y ∈ sigma1, δ ≤ ‖(G y : E)‖ := by
    by_cases hP : sigma1.Nonempty
    · obtain ⟨z, hz, hmin⟩ := IsCompact.exists_isMinOn hsigma1compact hP hgnormconton1
      let δ := min (normG z) (0.05)
      have hδ_pos : 0 < δ := lt_min_iff.mpr ⟨norm_pos_iff.mpr (hGavoids z hz), by norm_num⟩
      have hδ_lt_0_1 : δ < 0.1 := (min_le_right _ 0.05).trans_lt (by norm_num)
      have hδ_lower : ∀ y ∈ sigma1, normG y ≥ δ := fun y hy => (min_le_left _ _).trans (hmin hy)
      exact ⟨δ, hδ_pos, hδ_lt_0_1, hδ_lower⟩
    · exact ⟨0.05, by norm_num, by norm_num, fun y hy ↦ False.elim (hP ⟨y, hy⟩)⟩
  obtain ⟨P, hP_diff, hP_bound⟩ :=
    differentiable_approx_of_continuous hδ1 hsigmacompact (fun (y : E) => (G y : E)) (by fun_prop)
  have h0_notin_image : (0 : E) ∉ P '' sigma1 := by
    rintro ⟨y, hy, h⟩
    have hG : ‖(G y : E)‖ ≥ δ := hδ3 y hy
    have hP : ‖P y - G y‖ < δ := hP_bound y (Set.subset_union_left hy)
    simp only [h, _root_.zero_sub, norm_neg] at hP
    linarith
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  have hP_image_null : volume (P '' (sphere c ε)) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    hP_diff.differentiableOn
    (MeasureTheory.Measure.addHaar_sphere_of_ne_zero volume c (ne_of_gt hε1))
  obtain ⟨v, hvnorm, hv1, hv2⟩ : ∃ (v : E), ‖v‖ < δ ∧ ¬ v ∈ P '' sigma1 ∧ ¬ v ∈ P '' sigma2 := by
    obtain hsigma1empty | hsigma1nonempty := sigma1.eq_empty_or_nonempty
    · have hball_pos := measure_ball_pos volume (0 : E) hδ1
      have hnot_subset2 : ¬ (ball 0 δ ⊆ P '' sigma2) := by
        intro hsub
        have : volume (ball (0 : E) δ) ≤ volume (P '' sigma2) := measure_mono hsub
        rw [show volume (P '' sigma2) = 0 by simpa [sigma2] using hP_image_null] at this
        exact (not_lt_of_ge this) (measure_ball_pos volume (0 : E) hδ1)
      rcases Set.not_subset.1 hnot_subset2 with ⟨v, hv_in_ball, hv_notin_sigma2⟩
      exact ⟨v, mem_ball_zero_iff.mp hv_in_ball, by simp [hsigma1empty], hv_notin_sigma2⟩
    have hP_cont : ContinuousOn (fun v => ‖P v‖) sigma1 := by fun_prop
    let ⟨d, _, hd⟩ := IsCompact.exists_isMinOn hsigma1compact hsigma1nonempty hP_cont
    let k := min ‖P d‖ δ
    obtain ⟨v, hvnorm, hv1⟩ : ∃ a ∈ ball 0 k, a ∉ P '' sphere c ε := by
      rw [← Set.not_subset]
      intro hsub
      have : volume (ball (0 : E) k) ≤ 0 := by rw [← hP_image_null]; exact measure_mono hsub
      exact LT.lt.false (lt_of_lt_of_le (measure_ball_pos volume (0 : E)
        (lt_min_iff.mpr ⟨by simp only [norm_pos_iff, ne_eq]; grind, hδ1⟩)) this)
    refine ⟨v, ⟨by linarith [mem_ball_zero_iff.mp hvnorm, min_le_right ‖P d‖ δ],
      ⟨fun hin1 => ?_, fun hin2 ↦ hv1 hin2⟩⟩⟩
    rcases hin1 with ⟨x, hx, rfl⟩
    linarith [(isMinOn_iff.mp hd) x hx, mem_ball_zero_iff.mp hvnorm, min_le_left ‖P d‖ δ]
  let P' : C(E, E) := {toFun := fun y => P y - v, continuous_toFun:= by fun_prop}
  have hv_notin_sigma : v ∉ P '' sigma := by grind
  let Gtilde : E → E := fun y => P' (Phi y)
  have hGtilde_cont : ContinuousOn Gtilde (f '' closedBall 0 1) :=
    (ContinuousMap.continuous P').comp_continuousOn hPhicont
  have hGtilde_nonzero : ∀ y ∈ f '' closedBall 0 1, (P' ∘ Phi) y ≠ 0 :=
    fun y hy h_eq => (hv_notin_sigma) ⟨Phi y, hPhiimg y hy, sub_eq_zero.mp h_eq⟩
  have hpeturb_bound : ∀ y ∈ f '' (closedBall (0 : E) 1), ‖G y - Gtilde y‖ ≤ 1 := by
    intro y hy
    by_cases hP : ε < ‖y - c‖
    ·
      have hPhi : Phi y = y := by
        have hright : ε / ‖y - c‖ < 1 := by
          have hyc : 0 < ‖y - c‖ := by linarith
          rwa [div_lt_one hyc]
        simp [Phi, max_eq_right_of_lt hright]
      simp only [hPhi, Gtilde]
      calc
        ‖G y - P' y‖ = ‖G y - (P y - v)‖ := rfl
        _ ≤ _ := by grw [sub_sub_eq_add_sub, add_sub_right_comm, norm_add_le, norm_sub_rev,
          hP_bound y (Or.inl ⟨hy, le_of_lt hP⟩), add_comm, hvnorm]
        _ ≤ _ := by linarith
    ·
      simp only [not_lt] at hP
      have hy_neq_c : c ≠ y := by grind
      have hleft : 1 ≤ ε / ‖y - c‖ :=
        (one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy_neq_c)))).mpr hP
      have hPhi : Phi y = c + (ε / ‖y - c‖) • (y - c) := by grind [max_eq_left]
      have hyimg : Phi y ∈ sphere c ε := by
        simp [hPhi, mem_sphere_iff_norm, add_sub_cancel_left, norm_smul,
          (sub_ne_zero_of_ne (Ne.symm hy_neq_c)), hε1.le]
      have hP_approx_le : ‖P (Phi y)‖ ≤ ‖(G (Phi y) : E)‖ + δ := by
        linarith [norm_sub_rev (P (Phi y)) (G (Phi y) : E), hP_bound (Phi y) (Or.inr hyimg),
        norm_le_norm_add_norm_sub' (P (Phi y)) (G (Phi y))]
      have hG_phi_small : ‖(G (Phi y) : E)‖ ≤ 0.1 := by
        rw [dist_eq_norm] at hc1
        have hdist : ‖Phi y - f 0‖ < 2 * ε := calc
          ‖Phi y - f 0‖  ≤ ‖Phi y - c‖ + ‖c - f 0‖ := by grw [← sub_add_sub_cancel,norm_add_le]
          _ = ε + ‖c - f 0‖ := by rw [mem_sphere_iff_norm.mp hyimg]
          _ < ε + ε := add_lt_add_right hc1 ε
          _ = 2 * ε := by ring
        rw [← h2εeq, ← dist_eq_norm] at hdist
        grind [h2ε1 hdist, dist_zero_right]
      specialize hG_small y hP
      calc
        ‖G y - P' (Phi y)‖
          = ‖G y - (P (Phi y) - v)‖ := rfl
        _ ≤ ‖(G y : E)‖ + ‖P (Phi y)‖ + ‖v‖ := by grw [sub_sub_eq_add_sub, add_sub_right_comm,
          norm_add_le, norm_sub_le]
        _ ≤ _ := by linarith
  obtain ⟨y, hy1, hy2⟩ := (((hStability_of_zero)) Gtilde hGtilde_cont) hpeturb_bound
  exact hGtilde_nonzero y hy1 hy2
theorem invariance_of_domain_open_map (f : E → E) (U : Set E) (hU : IsOpen U)
    (hf_cont : ContinuousOn f U) (hf_inj : Set.InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨x, hxU, hfx⟩
  rw [isOpen_iff] at hU
  have hclosedball: ∀ x' ∈ U, ∃ ε' > 0, closedBall x' ε' ⊆ U := by
    intro x' hx'
    obtain ⟨ε, hε, hball⟩ := hU x' hx'
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (div_two_lt_of_pos hε)).trans hball⟩
  obtain ⟨ε, hε , hclosedball⟩ := hclosedball x hxU
  let g := fun (v : E) => ε • v + x
  have hg_inj : Function.Injective g := by simp [Function.Injective, g, hε.ne']
  have h_g_eq : g '' closedBall 0 1 = closedBall x ε := by
    rw [← Set.image_image (fun v ↦ v + x) (fun v ↦ ε • v) (closedBall 0 1), Set.image_smul,
      smul_unitClosedBall]
    simp only [Real.norm_eq_abs, Set.image_add_right, preimage_add_right_closedBall,
      sub_neg_eq_add, zero_add]
    rw [abs_of_pos hε]
  let e := f ∘ g
  have he_cont : ContinuousOn e (closedBall 0 1):=
    ContinuousOn.image_comp_continuous (h_g_eq ▸ hf_cont.mono hclosedball) (by fun_prop)
  have he_inj : Set.InjOn e (closedBall 0 1) := by
    rw [Set.InjOn.comp_iff hg_inj.injOn, h_g_eq]
    exact Set.InjOn.mono hclosedball hf_inj
  have h_interior : e 0 ∈ interior (e '' closedBall 0 1) :=
    invariance_of_domain_interior e he_cont he_inj
  refine ⟨interior (f '' U), ⟨interior_subset, isOpen_interior, ?_⟩⟩
  unfold e g at h_interior
  rw [Set.image_comp, h_g_eq] at h_interior
  simp only [Function.comp_apply, smul_zero, zero_add] at h_interior
  grw [hfx, hclosedball] at h_interior
  exact h_interior
theorem invariance_of_domain_partial_equiv {x : E} {s : Set E} {f : PartialEquiv E E}
    (hCont : ContinuousOn f f.source) : s ∈ nhds x → s ⊆ f.source →
    f '' s ∈ nhds (f x) := by
  intro hsin hsubset
  obtain ⟨a, ha1, ha2, ha3⟩ := _root_.mem_nhds_iff.mp hsin
  exact _root_.mem_nhds_iff.mpr ⟨f '' a, Set.image_mono ha1, invariance_of_domain_open_map (↑f) a
  ha2 (ContinuousOn.mono hCont (ha1.trans hsubset)) (Set.InjOn.mono (ha1.trans hsubset)
  (PartialEquiv.injOn f)), Set.mem_image_of_mem (↑f) ha3⟩
open Function ModelWithCorners TopologicalSpace
class HasInvarianceOfDomain (X : Type*) [TopologicalSpace X] : Prop where
  invariance_of_domain {x : X} {s : Set X} {f : PartialEquiv X X}
      (hCont : ContinuousOn f f.source) :
    s ∈ nhds x → s ⊆ f.source → f '' s ∈ nhds (f x)
theorem maps_nhds_to_nhds (X : Type*) [TopologicalSpace X]
    [instID : HasInvarianceOfDomain X] {x : X} {s : Set X} {f : PartialEquiv X X}
    (hCont : ContinuousOn f f.source) :
    s ∈ nhds x → s ⊆ f.source → f '' s ∈ nhds (f x) :=
  instID.invariance_of_domain hCont
instance instHasInvarianceOfDomainOfBrouwerFixedPoint : HasInvarianceOfDomain E where
  invariance_of_domain := invariance_of_domain_partial_equiv
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
theorem isOpen_range_of_isOpen_of_continuous_injective
    (I : ModelWithCorners 𝕜 E H) [HasInvarianceOfDomain E]
    {U : Set E} (hU : IsOpen U) (f : U → M)
    (hfcont : Continuous f) (hfinj : Function.Injective f) :
    IsOpen (Set.range f) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨u, rfl⟩
  let c : PartialEquiv M E := extChartAt I (f u)
  let f₀ : E → M :=
    Function.extend ((↑) : U → E) f (fun _ ↦ f u)
  have hf₀_eq (x : U) : f₀ x.1 = f x := by
    exact Function.Injective.extend_apply Subtype.val_injective f
      (fun _ ↦ f u) x
  have hf₀_cont : ContinuousOn f₀ U := by
    rw [continuousOn_iff_continuous_restrict]
    convert hfcont using 1
    funext x
    exact hf₀_eq x
  let W : Set E := U ∩ f₀ ⁻¹' c.source
  have hWopen : IsOpen W :=
    hf₀_cont.isOpen_inter_preimage hU (isOpen_extChartAt_source (I := I) (f u))
  have huW : u.1 ∈ W := by
    refine ⟨u.2, ?_⟩
    change f₀ u.1 ∈ c.source
    rw [hf₀_eq u]
    exact mem_extChartAt_source (I := I) (f u)
  let g : E → E := fun x ↦ c (f₀ x)
  have hg_cont : ContinuousOn g W := by
    apply (continuousOn_extChartAt (I := I) (f u)).comp
      (hf₀_cont.mono inter_subset_left)
    exact fun x hx ↦ hx.2
  have hg_inj : Set.InjOn g W := by
    intro x hx y hy hxy
    have hf₀xy : f₀ x = f₀ y :=
      c.injOn hx.2 hy.2 hxy
    have hfx :
        f (⟨x, hx.1⟩ : U) = f (⟨y, hy.1⟩ : U) := by
      rw [← hf₀_eq ⟨x, hx.1⟩, ← hf₀_eq ⟨y, hy.1⟩]
      exact hf₀xy
    exact congrArg Subtype.val (hfinj hfx)
  let φ : PartialEquiv E E :=
    hg_inj.toPartialEquiv g W
  have hφ_cont : ContinuousOn φ φ.source := by
    change ContinuousOn g W
    exact hg_cont
  have hWnhds : W ∈ nhds u.1 :=
    hWopen.mem_nhds huW
  have himage :
      g '' W ∈ nhds (g u.1) := by
    have h :=
      maps_nhds_to_nhds E hφ_cont hWnhds
        (show W ⊆ φ.source by
          change W ⊆ W
          exact subset_rfl)
    change g '' W ∈ nhds (g u.1) at h
    exact h
  obtain ⟨O, hOsub, hOopen, hguO⟩ :=
    _root_.mem_nhds_iff.mp himage
  let Z : Set M := c.source ∩ c ⁻¹' O
  have hZopen : IsOpen Z :=
    (continuousOn_extChartAt (I := I) (f u)).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := I) (f u)) hOopen
  have hfuZ : f u ∈ Z := by
    refine ⟨mem_extChartAt_source (I := I) (f u), ?_⟩
    change c (f u) ∈ O
    rw [← hf₀_eq u]
    exact hguO
  have hZrange : Z ⊆ Set.range f := by
    intro y hy
    have hcyO : c y ∈ O := hy.2
    obtain ⟨x, hxW, hxcoord⟩ := hOsub hcyO
    have hcy :
        c y = c (f₀ x) := by
      exact hxcoord.symm
    have hyf₀ : y = f₀ x :=
      c.injOn hy.1 hxW.2 hcy
    refine ⟨⟨x, hxW.1⟩, ?_⟩
    rw [← hf₀_eq ⟨x, hxW.1⟩]
    exact hyf₀.symm
  exact Filter.mem_of_superset (hZopen.mem_nhds hfuZ) hZrange
end LeanEval.Topology.ClassificationOfSurfaces.InvarianceOfDomain
end

/- ClassificationOfSurfaces.Moise.Brouwer -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
open scoped InnerProductSpace
noncomputable def fixedPointRayScale (p x : Plane) : ℝ :=
  let d := x - p
  let a := ⟪d, d⟫_ℝ
  let b := ⟪p, d⟫_ℝ
  (-b + Real.sqrt (b ^ 2 + a * (1 - ⟪p, p⟫_ℝ))) / a
private lemma fixedPointRayScale_mul_inner (p x : Plane) (hpx : p ≠ x) :
    ⟪x - p, x - p⟫_ℝ * fixedPointRayScale p x =
      -⟪p, x - p⟫_ℝ + Real.sqrt
        (⟪p, x - p⟫_ℝ ^ 2 + ⟪x - p, x - p⟫_ℝ * (1 - ⟪p, p⟫_ℝ)) := by
  rw [fixedPointRayScale]
  have hdenom : ⟪x - p, x - p⟫_ℝ ≠ 0 :=
    inner_self_ne_zero.mpr (sub_ne_zero.mpr hpx.symm)
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hdenom]
private lemma quadratic_root (a b c : ℝ) (ha : 0 < a) (hc : c ≤ 1) :
    a * ((-b + Real.sqrt (b ^ 2 + a * (1 - c))) / a) ^ 2 +
        2 * b * ((-b + Real.sqrt (b ^ 2 + a * (1 - c))) / a) + c = 1 := by
  let D := b ^ 2 + a * (1 - c)
  let t := (-b + Real.sqrt D) / a
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  have ht : a * t = -b + Real.sqrt D := by
    dsimp [t]
    field_simp [ha.ne']
  have hsqrt : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD
  change a * t ^ 2 + 2 * b * t + c = 1
  have htb : a * t + b = Real.sqrt D := by
    linarith
  calc
    a * t ^ 2 + 2 * b * t + c = ((a * t + b) ^ 2 - b ^ 2) / a + c := by
      field_simp [ha.ne']
      ring
    _ = (D - b ^ 2) / a + c := by rw [htb, hsqrt]
    _ = 1 := by
      dsimp [D]
      field_simp [ha.ne']
      ring
private lemma fixedPointRayScale_quadratic (p x : Plane) (hpx : p ≠ x)
    (hp : ‖p‖ ≤ 1) :
    ⟪x - p, x - p⟫_ℝ * fixedPointRayScale p x ^ 2 +
        2 * ⟪p, x - p⟫_ℝ * fixedPointRayScale p x + ⟪p, p⟫_ℝ = 1 := by
  have ha : 0 < ⟪x - p, x - p⟫_ℝ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr hpx.symm)
  have hc : ⟪p, p⟫_ℝ ≤ 1 := by
    rw [real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg p]
  simpa [fixedPointRayScale] using quadratic_root
    ⟪x - p, x - p⟫_ℝ ⟪p, x - p⟫_ℝ ⟪p, p⟫_ℝ ha hc
private lemma fixedPointRayEndpoint_mem_sphere (p x : Plane) (hpx : p ≠ x)
    (hp : ‖p‖ ≤ 1) :
    p + fixedPointRayScale p x • (x - p) ∈ Metric.sphere (0 : Plane) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hquad := fixedPointRayScale_quadratic p x hpx hp
  have hsq : ‖p + fixedPointRayScale p x • (x - p)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [real_inner_comm p (x - p)]
    nlinarith [hquad]
  nlinarith [norm_nonneg (p + fixedPointRayScale p x • (x - p))]
private lemma fixedPointRayScale_eq_one_of_mem_sphere (p x : Plane) (hpx : p ≠ x)
    (hp : ‖p‖ ≤ 1) (hx : ‖x‖ = 1) :
    fixedPointRayScale p x = 1 := by
  let a := ⟪x - p, x - p⟫_ℝ
  let b := ⟪p, x - p⟫_ℝ
  let c := ⟪p, p⟫_ℝ
  let t := fixedPointRayScale p x
  have hroot : a * t ^ 2 + 2 * b * t + c = 1 := by
    simpa [a, b, c, t] using fixedPointRayScale_quadratic p x hpx hp
  have hxinner : ⟪x, x⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hx]
    norm_num
  have hrootOne : a + 2 * b + c = 1 := by
    rw [show x = p + (x - p) by abel] at hxinner
    simp only [inner_add_left, inner_add_right] at hxinner
    rw [real_inner_comm p (x - p)] at hxinner
    dsimp only [a, b, c]
    nlinarith [hxinner]
  let s : EuclideanGeometry.Sphere Plane := ⟨0, 1⟩
  have hxmem : x ∈ s := by
    change dist x (0 : Plane) = 1
    simpa [dist_zero_right] using hx
  have hple : dist p s.center ≤ s.radius := by
    simpa [s, dist_zero_right] using hp
  have hgeom : 0 < ⟪x - p, x⟫_ℝ := by
    simpa [s] using
      (EuclideanGeometry.inner_pos_or_eq_of_dist_le_radius hxmem hple).resolve_right hpx.symm
  have hab : 0 < a + b := by
    have hinner : ⟪x - p, x⟫_ℝ = a + b := by
      calc
        ⟪x - p, x⟫_ℝ = ⟪x - p, (x - p) + p⟫_ℝ := by
          congr 1
          abel
        _ = a + b := by
          rw [inner_add_right, real_inner_comm p (x - p)]
    rwa [hinner] at hgeom
  have ht : a * t = -b + Real.sqrt (b ^ 2 + a * (1 - c)) := by
    simpa [a, b, c, t] using fixedPointRayScale_mul_inner p x hpx
  have hfactor : 0 < a * (t + 1) + 2 * b := by
    nlinarith [Real.sqrt_nonneg (b ^ 2 + a * (1 - c))]
  have hprod : (t - 1) * (a * (t + 1) + 2 * b) = 0 := by
    nlinarith [hroot, hrootOne]
  have htOne : t = 1 := by
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · exact False.elim (hfactor.ne' h)
  exact htOne
private lemma continuous_fixedPointRayScale
    (f : Metric.closedBall (0 : Plane) 1 → Metric.closedBall (0 : Plane) 1)
    (hf : Continuous f) (hne : ∀ x, f x ≠ x) :
    Continuous fun x ↦ fixedPointRayScale (f x).1 x.1 := by
  have hfv : Continuous fun x ↦ (f x).1 := continuous_subtype_val.comp hf
  have hxv : Continuous fun x : Metric.closedBall (0 : Plane) 1 ↦ x.1 :=
    continuous_subtype_val
  have hd : Continuous fun x ↦ x.1 - (f x).1 := hxv.sub hfv
  have ha : Continuous fun x ↦ ⟪x.1 - (f x).1, x.1 - (f x).1⟫_ℝ := hd.inner hd
  have hb : Continuous fun x ↦ ⟪(f x).1, x.1 - (f x).1⟫_ℝ := hfv.inner hd
  have hc : Continuous fun x ↦ ⟪(f x).1, (f x).1⟫_ℝ := hfv.inner hfv
  have hdisc : Continuous fun x ↦
      ⟪(f x).1, x.1 - (f x).1⟫_ℝ ^ 2 +
        ⟪x.1 - (f x).1, x.1 - (f x).1⟫_ℝ * (1 - ⟪(f x).1, (f x).1⟫_ℝ) :=
    hb.pow 2 |>.add (ha.mul (continuous_const.sub hc))
  have hdenom : ∀ x, ⟪x.1 - (f x).1, x.1 - (f x).1⟫_ℝ ≠ 0 := by
    intro x
    apply inner_self_ne_zero.mpr
    apply sub_ne_zero.mpr
    intro h
    apply hne x
    exact Subtype.ext h.symm
  change Continuous fun x ↦
    (-⟪(f x).1, x.1 - (f x).1⟫_ℝ +
      Real.sqrt (⟪(f x).1, x.1 - (f x).1⟫_ℝ ^ 2 +
        ⟪x.1 - (f x).1, x.1 - (f x).1⟫_ℝ *
          (1 - ⟪(f x).1, (f x).1⟫_ℝ))) /
      ⟪x.1 - (f x).1, x.1 - (f x).1⟫_ℝ
  have hsqrt : Continuous fun x ↦
      Real.sqrt (⟪(f x).1, x.1 - (f x).1⟫_ℝ ^ 2 +
        ⟪x.1 - (f x).1, x.1 - (f x).1⟫_ℝ *
          (1 - ⟪(f x).1, (f x).1⟫_ℝ)) := by
    exact Real.continuous_sqrt.comp hdisc
  exact (hb.neg.add hsqrt).div ha hdenom
theorem brouwer_fixed_point_planeClosedUnitBall
    (f : Metric.closedBall (0 : Plane) 1 → Metric.closedBall (0 : Plane) 1)
    (hf : Continuous f) :
    ∃ x, f x = x := by
  by_contra hfixed
  have hne : ∀ x, f x ≠ x := by
    intro x hx
    exact hfixed ⟨x, hx⟩
  let r : Metric.closedBall (0 : Plane) 1 → Metric.sphere (0 : Plane) 1 := fun x ↦
    ⟨(f x).1 + fixedPointRayScale (f x).1 x.1 • (x.1 - (f x).1), by
      apply fixedPointRayEndpoint_mem_sphere
      · intro heq
        apply hne x
        exact Subtype.ext heq
      · have hp := (f x).2
        rw [Metric.mem_closedBall, dist_zero_right] at hp
        exact hp⟩
  apply no_retraction_planeClosedUnitBall
  refine ⟨r, ?_, ?_⟩
  · apply Continuous.subtype_mk
    have hfv : Continuous fun x ↦ (f x).1 := continuous_subtype_val.comp hf
    have hxv : Continuous fun x : Metric.closedBall (0 : Plane) 1 ↦ x.1 :=
      continuous_subtype_val
    exact hfv.add ((continuous_fixedPointRayScale f hf hne).smul (hxv.sub hfv))
  · intro z
    apply Subtype.ext
    let x : Metric.closedBall (0 : Plane) 1 :=
      ⟨z.1, Metric.mem_closedBall.mpr z.2.le⟩
    have hpx : (f x).1 ≠ z.1 := by
      intro heq
      apply hne x
      exact Subtype.ext heq
    have hp : ‖(f x).1‖ ≤ 1 := by
      have hp := (f x).2
      rw [Metric.mem_closedBall, dist_zero_right] at hp
      exact hp
    have hz : ‖z.1‖ = 1 := by
      exact mem_sphere_zero_iff_norm.mp z.2
    have hscale := fixedPointRayScale_eq_one_of_mem_sphere (f x).1 z.1 hpx hp hz
    change (f x).1 + fixedPointRayScale (f x).1 z.1 • (z.1 - (f x).1) = z.1
    rw [hscale, one_smul]
    abel
instance :
    LeanEval.Topology.ClassificationOfSurfaces.InvarianceOfDomain.BrouwerFixedPoint Plane where
  brouwer_fixed_point := brouwer_fixed_point_planeClosedUnitBall
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.EmbeddedComplexValence -/
section
open scoped Manifold
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
open InvarianceOfDomain
private theorem max_pos_add_max_neg_eq_abs (x : ℝ) :
    max x 0 + max (-x) 0 = |x| := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero,
      abs_of_nonneg hx]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx'), zero_add,
      abs_of_nonpos hx']
private theorem max_pos_sub_max_neg_eq_self (x : ℝ) :
    max x 0 - max (-x) 0 = x := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx'), zero_sub,
      neg_neg]
section
variable {S : Type*} [TopologicalSpace S]
variable [ChartedSpace (EuclideanHalfSpace 2) S]
private theorem exists_pair_pages_open_neighborhood
    {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) (ι : GeometricRealization V F → S)
    (hι : _root_.Topology.IsEmbedding ι) (t u : Finset V) (htF : t ∈ F) (huF : u ∈ F)
    (a b c d : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d)
    (htc : t = insert c {a, b}) (hud : u = insert d {a, b}) :
    ∃ edgeMid : GeometricRealization V F, ∃ W : Set S,
      W ∈ nhds (ι edgeMid) ∧
        edgeMid.1 = (1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1 ∧
        ∀ y : GeometricRealization V F, ι y ∈ W → ∀ k : V,
          k ≠ a → k ≠ b → k ≠ c → k ≠ d → y.1 k = 0 := by
  let O : Set Plane := {x | |x 0| < 1 / 4 ∧ |x 1| < 1 / 4}
  have hOopen : IsOpen O := by
    have h0 : Continuous (fun x : Plane ↦ |x 0|) := by fun_prop
    have h1 : Continuous (fun x : Plane ↦ |x 1|) := by fun_prop
    exact (isOpen_lt h0 continuous_const).inter (isOpen_lt h1 continuous_const)
  let weight (x : Plane) : V → ℝ :=
    (1 / 2 - x 0) • Pi.single a 1 +
      (1 / 2 + x 0 - |x 1|) • Pi.single b 1 +
      max (x 1) 0 • Pi.single c 1 + max (-x 1) 0 • Pi.single d 1
  have weight_a (x : Plane) : weight x a = 1 / 2 - x 0 := by
    simp [weight, hab, hac, had]
  have weight_b (x : Plane) : weight x b = 1 / 2 + x 0 - |x 1| := by
    simp [weight, hab, hbc, hbd]
  have weight_c (x : Plane) : weight x c = max (x 1) 0 := by
    simp [weight, hac, hbc, hcd]
  have weight_d (x : Plane) : weight x d = max (-x 1) 0 := by
    simp [weight, had, hbd, hcd]
  have weight_other (x : Plane) {z : V}
      (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) (hzd : z ≠ d) : weight x z = 0 := by
    simp [weight, hza, hzb, hzc, hzd]
  have sum_pi_single (q : V) : ∑ z, Pi.single q (1 : ℝ) z = 1 := by
    rw [Fintype.sum_eq_single q]
    · simp
    · intro z hz
      exact Pi.single_eq_of_ne hz 1
  have weight_nonneg (x : O) (z : V) : 0 ≤ weight x.1 z := by
    by_cases hza : z = a
    · subst z
      rw [weight_a]
      linarith [(abs_lt.mp x.2.1).2]
    by_cases hzb : z = b
    · subst z
      rw [weight_b]
      linarith [(abs_lt.mp x.2.1).1, x.2.2]
    by_cases hzc : z = c
    · subst z
      rw [weight_c]
      exact le_max_right _ _
    by_cases hzd : z = d
    · subst z
      rw [weight_d]
      exact le_max_right _ _
    rw [weight_other _ hza hzb hzc hzd]
  have weight_sum (x : Plane) : ∑ z, weight x z = 1 := by
    simp_rw [weight, Pi.add_apply, Pi.smul_apply]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum,
      sum_pi_single a, sum_pi_single b, sum_pi_single c, sum_pi_single d]
    simp only [smul_eq_mul, mul_one]
    linarith [max_pos_add_max_neg_eq_abs (x 1)]
  have weight_supported (x : O) : ∃ s ∈ F, ∀ z ∉ s, weight x.1 z = 0 := by
    by_cases hx : 0 ≤ x.1 1
    · refine ⟨t, htF, ?_⟩
      intro z hzt
      have hza : z ≠ a := fun h ↦ hzt (h ▸ by simp [htc])
      have hzb : z ≠ b := fun h ↦ hzt (h ▸ by simp [htc])
      have hzc : z ≠ c := fun h ↦ hzt (h ▸ by simp [htc])
      by_cases hzd : z = d
      · subst z
        rw [weight_d, max_eq_right (neg_nonpos.mpr hx)]
      · exact weight_other _ hza hzb hzc hzd
    · have hx' : x.1 1 ≤ 0 := le_of_not_ge hx
      refine ⟨u, huF, ?_⟩
      intro z hzu
      have hza : z ≠ a := fun h ↦ hzu (h ▸ by simp [hud])
      have hzb : z ≠ b := fun h ↦ hzu (h ▸ by simp [hud])
      have hzd : z ≠ d := fun h ↦ hzu (h ▸ by simp [hud])
      by_cases hzc : z = c
      · subst z
        rw [weight_c, max_eq_right hx']
      · exact weight_other _ hza hzb hzc hzd
  let fan : O → GeometricRealization V F := fun x ↦
    ⟨weight x.1, ⟨weight_nonneg x, weight_sum x.1⟩, weight_supported x⟩
  have fan_continuous : Continuous fan := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro z
    change Continuous fun x : O ↦ weight x.1 z
    simp only [weight, Pi.add_apply, Pi.smul_apply]
    fun_prop
  have fan_injective : Function.Injective fan := by
    intro x y hxy
    apply Subtype.ext
    apply PiLp.ext
    intro i
    have hval : weight x.1 = weight y.1 := congrArg Subtype.val hxy
    fin_cases i
    · change x.1 (0 : Fin 2) = y.1 (0 : Fin 2)
      have ha := congrFun hval a
      rw [weight_a, weight_a] at ha
      linarith
    · change x.1 (1 : Fin 2) = y.1 (1 : Fin 2)
      have hc := congrFun hval c
      have hd := congrFun hval d
      rw [weight_c, weight_c] at hc
      rw [weight_d, weight_d] at hd
      linarith [max_pos_sub_max_neg_eq_self (x.1 1),
        max_pos_sub_max_neg_eq_self (y.1 1)]
  let pairMap : O → S := fun x ↦ ι (fan x)
  have pairOpen : IsOpen (Set.range pairMap) :=
    isOpen_range_of_isOpen_of_continuous_injective
      (modelWithCornersEuclideanHalfSpace 2) hOopen pairMap
        (hι.continuous.comp fan_continuous) (hι.injective.comp fan_injective)
  let zeroO : O := ⟨0, by simp [O]⟩
  have midpoint_weight : weight zeroO.1 =
      (1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1 := by
    funext z
    by_cases hza : z = a
    · subst z
      simp [weight, zeroO, hab, had]
    by_cases hzb : z = b
    · subst z
      simp [weight, zeroO, hab, hbd]
    simp [weight, zeroO, hza, hzb]
  let edgeMid : GeometricRealization V F := fan zeroO
  refine ⟨edgeMid, Set.range pairMap, pairOpen.mem_nhds ⟨zeroO, rfl⟩, ?_, ?_⟩
  · exact midpoint_weight
  · intro y hy k hka hkb hkc hkd
    obtain ⟨x, hx⟩ := hy
    have hsource : fan x = y := hι.injective hx
    have hk := congrFun (congrArg Subtype.val hsource) k
    change weight x.1 k = y.1 k at hk
    rw [weight_other _ hka hkb hkc hkd] at hk
    exact hk.symm
theorem edge_valence_le_two_of_isEmbedding
    {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (Finset V))
    (hcard : ∀ t ∈ F, t.card = 3)
    (ι : GeometricRealization V F → S)
    (hι : _root_.Topology.IsEmbedding ι)
    (e : Finset V) (hecard : e.card = 2) :
    (F.filter fun t ↦ e ⊆ t).card ≤ 2 := by
  classical
  by_contra hnot
  have hthree : 2 < (F.filter fun t ↦ e ⊆ t).card := by omega
  obtain ⟨t, u, v, ht, hu, hv, htu, htv, huv⟩ :=
    Finset.two_lt_card_iff.mp hthree
  have htF : t ∈ F := (Finset.mem_filter.mp ht).1
  have huF : u ∈ F := (Finset.mem_filter.mp hu).1
  have hvF : v ∈ F := (Finset.mem_filter.mp hv).1
  have het : e ⊆ t := (Finset.mem_filter.mp ht).2
  have heu : e ⊆ u := (Finset.mem_filter.mp hu).2
  have hev : e ⊆ v := (Finset.mem_filter.mp hv).2
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hecard
  have extra_vertex
      (s : Finset V) (hsF : s ∈ F) (hes : e ⊆ s) :
      ∃ c : V, c ∉ e ∧ s = insert c e := by
    have hdiffcard : (s \ e).card = 1 := by
      rw [Finset.card_sdiff_of_subset hes, hcard s hsF, hecard]
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hdiffcard
    refine ⟨c, ?_, ?_⟩
    · have hcMem : c ∈ s \ e := by rw [hc]; simp
      exact (Finset.mem_sdiff.mp hcMem).2
    · symm
      rw [← Finset.sdiff_union_of_subset hes, hc]
      simp
  obtain ⟨c, hce, htc⟩ := extra_vertex t htF het
  obtain ⟨d, hde, hud⟩ := extra_vertex u huF heu
  obtain ⟨k, hke, hvk⟩ := extra_vertex v hvF hev
  have hac : a ≠ c := by
    intro h
    apply hce
    rw [← h]
    simp [he]
  have hbc : b ≠ c := by
    intro h
    apply hce
    rw [← h]
    simp [he]
  have had : a ≠ d := by
    intro h
    apply hde
    rw [← h]
    simp [he]
  have hbd : b ≠ d := by
    intro h
    apply hde
    rw [← h]
    simp [he]
  have hak : a ≠ k := by
    intro h
    apply hke
    rw [← h]
    simp [he]
  have hbk : b ≠ k := by
    intro h
    apply hke
    rw [← h]
    simp [he]
  have hcd : c ≠ d := by
    intro h
    apply htu
    rw [htc, hud, h]
  have hck : c ≠ k := by
    intro h
    apply htv
    rw [htc, hvk, h]
  have hdk : d ≠ k := by
    intro h
    apply huv
    rw [hud, hvk, h]
  have sum_pi_single (q : V) :
      ∑ z, Pi.single q (1 : ℝ) z = 1 := by
    rw [Fintype.sum_eq_single q]
    · simp
    · intro z hz
      exact Pi.single_eq_of_ne hz 1
  obtain ⟨edgeMid, W, hedgeOpen, midpoint_weight, hWsupport⟩ :=
    exists_pair_pages_open_neighborhood F ι hι t u htF huF a b c d hab hac hbc had hbd
      hcd (by simpa [he] using htc) (by simpa [he] using hud)
  let thirdWeight (r : Set.Icc (0 : ℝ) 1) : V → ℝ :=
    ((1 - r.1) / 2) • Pi.single a 1 +
      ((1 - r.1) / 2) • Pi.single b 1 +
      r.1 • Pi.single k 1
  have third_nonneg (r : Set.Icc (0 : ℝ) 1) (z : V) :
      0 ≤ thirdWeight r z := by
    have hcoef : 0 ≤ (1 - r.1) / 2 := by
      exact div_nonneg (sub_nonneg.mpr r.2.2) (by norm_num)
    by_cases hza : z = a
    · subst z
      simpa [thirdWeight, hab, hak] using hcoef
    by_cases hzb : z = b
    · subst z
      simpa [thirdWeight, hab, hbk] using hcoef
    by_cases hzk : z = k
    · subst z
      simpa [thirdWeight, hak, hbk] using r.2.1
    simp [thirdWeight, hza, hzb, hzk]
  have third_sum (r : Set.Icc (0 : ℝ) 1) :
      ∑ z, thirdWeight r z = 1 := by
    simp_rw [thirdWeight, Pi.add_apply, Pi.smul_apply]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum]
    rw [sum_pi_single a, sum_pi_single b, sum_pi_single k]
    ring
  have third_supported (r : Set.Icc (0 : ℝ) 1) :
      ∃ s ∈ F, ∀ z ∉ s, thirdWeight r z = 0 := by
    refine ⟨v, hvF, ?_⟩
    intro z hzv
    have hza : z ≠ a := fun h ↦ hzv (h ▸ hev (by simp [he]))
    have hzb : z ≠ b := fun h ↦ hzv (h ▸ hev (by simp [he]))
    have hzk : z ≠ k := fun h ↦ hzv (h ▸ by
      rw [hvk]
      exact Finset.mem_insert_self _ _)
    simp [thirdWeight, hza, hzb, hzk]
  let third : Set.Icc (0 : ℝ) 1 → GeometricRealization V F :=
    fun r ↦
      ⟨thirdWeight r, ⟨third_nonneg r, third_sum r⟩,
        third_supported r⟩
  have third_continuous : Continuous third := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro z
    change Continuous fun r : Set.Icc (0 : ℝ) 1 ↦ thirdWeight r z
    simp only [thirdWeight, Pi.add_apply, Pi.smul_apply]
    fun_prop
  let zeroIcc : Set.Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  have third_zero : third zeroIcc = edgeMid := by
    apply Subtype.ext
    change thirdWeight zeroIcc = edgeMid.1
    rw [midpoint_weight]
    funext z
    simp [thirdWeight, zeroIcc]
  have hpre :
      (ι ∘ third) ⁻¹' W ∈ nhds zeroIcc := by
    have hcont : Continuous (ι ∘ third) :=
      hι.continuous.comp third_continuous
    apply hcont.continuousAt
    change W ∈ nhds (ι (third zeroIcc))
    rw [third_zero]
    exact hedgeOpen
  obtain ⟨G, hGsub, hGopen, hzeroG⟩ :=
    _root_.mem_nhds_iff.mp hpre
  obtain ⟨ε, hεpos, hεball⟩ :=
    Metric.isOpen_iff.mp hGopen zeroIcc hzeroG
  let r₀ : ℝ := min (ε / 2) (1 / 2)
  have hr₀pos : 0 < r₀ := lt_min (half_pos hεpos) (by norm_num)
  have hr₀one : r₀ ≤ 1 := by
    exact (min_le_right _ _).trans (by norm_num)
  let r : Set.Icc (0 : ℝ) 1 := ⟨r₀, le_of_lt hr₀pos, hr₀one⟩
  have hrzero : r ≠ zeroIcc := by
    intro h
    have : r₀ = 0 := congrArg Subtype.val h
    linarith
  have hrG : r ∈ G := by
    apply hεball
    change dist r zeroIcc < ε
    rw [Subtype.dist_eq, Real.dist_eq]
    change |r₀ - 0| < ε
    rw [sub_zero, abs_of_pos hr₀pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hεpos)
  have hrPair : ι (third r) ∈ W :=
    hGsub hrG
  have hkThird : thirdWeight r k = r₀ := by
    simp [thirdWeight, r, hak, hbk]
  have hkZero := hWsupport (third r) hrPair k
    (Ne.symm hak) (Ne.symm hbk) (Ne.symm hck) (Ne.symm hdk)
  change thirdWeight r k = 0 at hkZero
  rw [hkThird] at hkZero
  linarith
end
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end


/-! Realizing the union of a family of simplices by gluing whole common edges. -/

namespace PoincareFaceGluing
open Set

variable {V : Type} [Fintype V] (F : Finset (Finset V))

abbrev Face := {f : Finset V // f ∈ F}
abbrev Carrier := {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ f ∈ F, ∀ u ∉ f, x u = 0}
abbrev Piece (f : Face F) := {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∀ u ∉ f.1, x u = 0}
abbrev Copies := Σ f : Face F, Piece F f

def Across (x y : Copies F) : Prop :=
  x.2.1 = y.2.1 ∧ ∃ e : Finset V, e.card = 2 ∧ e ⊆ x.1.1 ∧ e ⊆ y.1.1

def gluePoint (x : Copies F) : Carrier F :=
  ⟨x.2.1, x.2.2.1, x.1.1, x.1.2, x.2.2.2⟩

theorem continuous_gluePoint : Continuous (gluePoint F) := by
  apply continuous_sigma
  intro f
  exact continuous_subtype_val.subtype_mk _

theorem compact_piece (f : Face F) : CompactSpace (Piece F f) := by
  have h (v : V) : IsClosed {x : V → ℝ | x v = 0} :=
    isClosed_eq (continuous_apply v) continuous_const
  have hclosed : IsClosed {x : V → ℝ | ∀ v ∉ f.1, x v = 0} := by
    simpa only [Set.ofPred_forall] using
      (isClosed_iInter (fun v => isClosed_iInter (fun _ : v ∉ f.1 => h v)))
  exact isCompact_iff_compactSpace.mp ((isCompact_stdSimplex ℝ V).inter_right hclosed)

theorem samePoint
    (star : ∀ (v : V) (f g : Face F), v ∈ f.1 → v ∈ g.1 →
      Relation.ReflTransGen (fun a b : Face F =>
        ∃ e : Finset V, e.card = 2 ∧ v ∈ e ∧ e ⊆ a.1 ∧ e ⊆ b.1) f g)
    (a b : Copies F) (h : a.2.1 = b.2.1) :
    Quot.mk (Across F) a = Quot.mk (Across F) b := by
  classical
  rcases a with ⟨f, x, hx, hf⟩
  rcases b with ⟨g, y, hy, hg⟩
  change x = y at h
  subst y
  by_cases he : ∃ e : Finset V, e.card = 2 ∧ e ⊆ f.1 ∧ e ⊆ g.1
  · exact Quot.sound (show Across F _ _ from ⟨rfl, he⟩)
  have hv : ∃ v, x v ≠ 0 := by
    by_contra! hzero
    have hsum := hx.2
    simp [hzero] at hsum
  obtain ⟨v, hv⟩ := hv
  have hs {u : V} (hu : x u ≠ 0) : u ∈ f.1 ∧ u ∈ g.1 :=
    ⟨by_contra fun hn => hu (hf u hn), by_contra fun hn => hu (hg u hn)⟩
  obtain ⟨hvf, hvg⟩ := hs hv
  have onlyv {u : V} (hu : x u ≠ 0) : u = v := by
    by_contra hne
    obtain ⟨huf, hug⟩ := hs hu
    exact he ⟨{u,v}, by simp [hne], Finset.insert_subset_iff.mpr ⟨huf, Finset.singleton_subset_iff.mpr hvf⟩,
      Finset.insert_subset_iff.mpr ⟨hug, Finset.singleton_subset_iff.mpr hvg⟩⟩
  have support (t : Face F) (hvt : v ∈ t.1) : ∀ u ∉ t.1, x u = 0 := by
    intro u hut
    by_contra hne
    exact hut ((onlyv hne).symm ▸ hvt)
  let mk (t : Face F) (ht : v ∈ t.1) : Quot (Across F) :=
    Quot.mk _ ⟨t, x, hx, support t ht⟩
  have walk (t : Face F)
      (ht : Relation.ReflTransGen (fun a b : Face F =>
        ∃ e : Finset V, e.card = 2 ∧ v ∈ e ∧ e ⊆ a.1 ∧ e ⊆ b.1) f t) :
      ∃ ht' : v ∈ t.1, mk f hvf = mk t ht' := by
    induction ht with
    | refl => exact ⟨hvf,rfl⟩
    | tail _ hstep ih =>
      obtain ⟨hv', hprev⟩ := ih
      obtain ⟨e, hc, hve, he₁, he₂⟩ := hstep
      exact ⟨he₂ hve, hprev.trans (Quot.sound (show Across F _ _ from ⟨rfl,e,hc,he₁,he₂⟩))⟩
  obtain ⟨_, hpath⟩ := walk g (star v f g hvf hvg)
  exact hpath

theorem homeomorphic
    (star : ∀ (v : V) (f g : Face F), v ∈ f.1 → v ∈ g.1 →
      Relation.ReflTransGen (fun a b : Face F =>
        ∃ e : Finset V, e.card = 2 ∧ v ∈ e ∧ e ⊆ a.1 ∧ e ⊆ b.1) f g) :
    Nonempty (Quot (Across F) ≃ₜ Carrier F) := by
  classical
  letI (f : Face F) : CompactSpace (Piece F f) := compact_piece F f
  let map : Quot (Across F) → Carrier F :=
    Quot.lift (gluePoint F) (fun _ _ h => Subtype.ext h.1)
  have hinj : Function.Injective map := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact samePoint F star a b (congrArg Subtype.val h)
  have hsurj : Function.Surjective map := by
    intro x
    obtain ⟨f, hF, hs⟩ := x.2.2
    exact ⟨Quot.mk _ ⟨⟨f,hF⟩, x.1, x.2.1, hs⟩, rfl⟩
  let e := Equiv.ofBijective map ⟨hinj,hsurj⟩
  have hcont : Continuous map := continuous_quot_lift _ (continuous_gluePoint F)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hcont⟩

end PoincareFaceGluing

open LeanEval.Topology.ClassificationOfSurfaces
theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro M _ _ _ _ _ _ V _ _ F T C G cards carrier stars
  obtain ⟨e⟩ := carrier
  obtain ⟨g⟩ := PoincareFaceGluing.homeomorphic F stars
  exact Moise.edge_valence_le_two_of_isEmbedding F cards (g.symm.trans e) (g.symm.trans e).isEmbedding
