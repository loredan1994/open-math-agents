import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Connected dual graph of a triangulated compact surface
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
theorem subset_stdSimplex : GeometricRealization V F ⊆ stdSimplex ℝ V :=
  fun _ hx => hx.1
theorem isClosed : IsClosed (GeometricRealization V F) := by
  have hrepr : GeometricRealization V F =
      stdSimplex ℝ V ∩ ⋃ t ∈ F, {x : V → ℝ | ∀ v ∉ t, x v = 0} := by
    ext x
    simp [GeometricRealization, Set.mem_iUnion]
  rw [hrepr]
  refine (isClosed_stdSimplex ℝ V).inter ?_
  refine Set.Finite.isClosed_biUnion F.finite_toSet ?_
  intro t _
  have hInter : {x : V → ℝ | ∀ v ∉ t, x v = 0} =
      ⋂ v ∈ {v : V | v ∉ t}, {x : V → ℝ | x v = 0} := by
    ext x
    simp
  rw [hInter]
  exact isClosed_biInter fun v _ => isClosed_eq (continuous_apply v) continuous_const
theorem isCompact : IsCompact (GeometricRealization V F) :=
  (isCompact_stdSimplex ℝ V).of_isClosed_subset isClosed subset_stdSimplex
instance : CompactSpace (GeometricRealization V F) :=
  isCompact_iff_compactSpace.mp isCompact
end GeometricRealization
namespace TriangleFamily
variable {Vertex : Type*} [DecidableEq Vertex]
abbrev Face (faces : Finset (Finset Vertex)) :=
  {t : Finset Vertex // t ∈ faces}
def FaceAdjacent (faces : Finset (Finset Vertex)) (f g : Face faces) : Prop :=
  ∃ e : Finset Vertex, e.card = 2 ∧ e ⊆ f.1 ∧ e ⊆ g.1
theorem card_inter_le_one_of_not_faceAdjacent
    {faces : Finset (Finset Vertex)} {f g : Face faces}
    (h : ¬ FaceAdjacent faces f g) :
    (f.1 ∩ g.1).card ≤ 1 := by
  by_contra hcard
  have htwo : 2 ≤ (f.1 ∩ g.1).card := by omega
  obtain ⟨e, heSub, heCard⟩ := Finset.exists_subset_card_eq htwo
  apply h
  exact ⟨e, heCard, heSub.trans Finset.inter_subset_left,
    heSub.trans Finset.inter_subset_right⟩
def IsDualConnected (faces : Finset (Finset Vertex)) : Prop :=
  ∀ f g : Face faces, Relation.ReflTransGen (FaceAdjacent faces) f g
section Geometric
variable [Fintype Vertex]
end Geometric
end TriangleFamily
structure GeometricTriangulation (S : Type*) [TopologicalSpace S] where
  Vertex : Type
  [vertexFintype : Fintype Vertex]
  [vertexDecidableEq : DecidableEq Vertex]
  faces : Finset (Finset Vertex)
  faces_card : ∀ t ∈ faces, t.card = 3
  homeo : GeometricRealization Vertex faces ≃ₜ S
instance {S : Type*} [TopologicalSpace S] (T : GeometricTriangulation S) : Fintype T.Vertex := T.vertexFintype
instance {S : Type*} [TopologicalSpace S] (T : GeometricTriangulation S) : DecidableEq T.Vertex := T.vertexDecidableEq
namespace GeometricTriangulation
variable {S : Type*} [TopologicalSpace S] (T : GeometricTriangulation S)
include T in
theorem t2Space : T2Space S :=
  Topology.IsEmbedding.t2Space (Homeomorph.isEmbedding T.homeo.symm)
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
theorem plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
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
omit [ChartedSpace H M] in
variable (I) (M) in
theorem independence_of_interior [HasInvarianceOfDomain E] {x : M}
    {f g : OpenPartialHomeomorph M H} (hfSource : x ∈ f.source) (hgSource : x ∈ g.source) :
    I (f x) ∈ interior (range I) → I (g x) ∈ interior (range I) := by
  intro hfInterior
  apply mem_interior_iff_mem_nhds.mp at hfInterior
  apply mem_interior_iff_mem_nhds.mpr
  let f' : PartialEquiv M E := f.toPartialEquiv.trans I.toPartialEquiv
  have hf'symmCont : ContinuousOn f'.symm f'.target := by
    apply ContinuousOn.comp (OpenPartialHomeomorph.continuousOn f.symm) ?_ ?_
    · simp only [PartialEquiv.restr_coe_symm, toPartialEquiv_coe_symm]
      exact continuousOn_symm I
    · simp only [PartialEquiv.symm_source, PartialEquiv.restr_coe_symm,
        toPartialEquiv_coe_symm, OpenPartialHomeomorph.symm_toPartialEquiv]
      simp only [f', PartialEquiv.trans_target, target_eq, toPartialEquiv_coe_symm]
      exact fun _ hy ↦ mem_preimage.mp <| mem_of_mem_inter_right hy
  let U₀ : Set M := f.source ∩ g.source
  have hU₀nhds : U₀ ∈ nhds x := by
    apply IsOpen.mem_nhds (IsOpen.inter f.open_source g.open_source) ⟨hfSource, hgSource⟩
  let U : Set E := (f') '' U₀
  have hUf'target : U ⊆ f'.target := by
    rw [← f'.image_source_eq_target]
    apply image_mono
    simpa only [f', PartialEquiv.trans_source, source_eq, preimage_univ, inter_univ] using
      (inter_subset_left : U₀ ⊆ f.source)
  have hf'MapsToU : MapsTo f'.symm U U₀ := by
    intro _ ⟨_, _, hzy⟩
    subst hzy
    simp_all [f', U₀]
  let g' : PartialEquiv M E := g.toPartialEquiv.trans I.toPartialEquiv
  have hg'Cont : ContinuousOn g' U₀ := by
    apply ContinuousOn.mono ?_ <| show U₀ ⊆ g.source by exact inter_subset_right
    apply ContinuousOn.comp ?_ g.continuousOn g.mapsTo
    apply ContinuousOn.mono ?_ (fun _ _ ↦ trivial)
    exact continuousOn_univ.mpr <| I.continuous
  let φ : PartialEquiv E E := f'.symm.trans g'
  have hφCont : ContinuousOn φ U := by
    simp only [PartialEquiv.coe_trans, φ]
    apply ContinuousOn.comp (g := g') hg'Cont ?_ hf'MapsToU
    exact ContinuousOn.mono hf'symmCont hUf'target
  rw [← show φ (I (f x)) = I (g x)
      by simp [φ, f', g', OpenPartialHomeomorph.left_inv f hfSource]]
  have hUφsource : U ⊆ φ.source := by
    rw [PartialEquiv.trans_source]
    simp only [PartialEquiv.symm_source, subset_inter_iff]
    simp_all only [PartialEquiv.coe_trans_symm, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
      toPartialEquiv_coe_symm, PartialEquiv.trans_target, target_eq, Filter.inter_mem_iff,
      PartialEquiv.coe_trans, toPartialEquiv_coe, OpenPartialHomeomorph.toFun_eq_coe, comp_apply,
      subset_inter_iff, image_subset_iff, mapsTo_inter, mapsTo_image_iff, and_self,
      PartialEquiv.trans_source, source_eq, preimage_univ, inter_univ, true_and, f', U₀, U, g', φ]
    exact hf'MapsToU.2
  have hUNhds : U ∈ nhds (I (f x)) := by
    apply nhds_of_nhdsWithin_of_nhds hfInterior
    rw [show U = I '' (f '' U₀) by rw [← image_comp I f U₀]; rfl]
    apply image_mem_nhdsWithin I
    exact OpenPartialHomeomorph.image_mem_nhds f hfSource hU₀nhds
  let φ' : PartialEquiv E E := φ.restr U
  have hφCont'U : ContinuousOn φ' U := by
    simpa only [φ', PartialEquiv.restr_coe] using hφCont
  have hφ'Cont : ContinuousOn φ' φ'.source := by
    rw [PartialEquiv.restr_source φ U]
    exact ContinuousOn.mono hφCont'U inter_subset_right
  have : U ⊆ φ'.source := by
    rw [PartialEquiv.restr_source]
    exact subset_inter hUφsource fun _ a ↦ a
  obtain hMapsNhds := maps_nhds_to_nhds E hφ'Cont hUNhds this
  have : (φ') '' U ⊆ range I := by
    rintro _ ⟨z, _, hzy⟩
    rw [← hzy]
    exact mem_range_self (g (f'.symm z))
  exact Filter.mem_of_superset hMapsNhds this
variable (I) in
theorem isInteriorPoint_iff_any_chart {x : M} [HasInvarianceOfDomain E]
    {f : OpenPartialHomeomorph M H} (hfSource : x ∈ f.source) :
    I.IsInteriorPoint x ↔ I (f x) ∈ interior (range I) := by
  constructor <;> intro hx
  · apply isInteriorPoint_iff.mp at hx
    exact (independence_of_interior I M (ChartedSpace.mem_chart_source x) hfSource)
          (by exact (interior_mono <| extChartAt_target_subset_range x) hx)
  · apply isInteriorPoint_iff.mpr
    apply (chartAt H x).mem_interior_extend_target
          ((chartAt H x).map_source <| ChartedSpace.mem_chart_source x)
    exact independence_of_interior I M hfSource (ChartedSpace.mem_chart_source x) hx
variable (I) in
theorem isBoundaryPoint_iff_any_chart {x : M} [HasInvarianceOfDomain E]
    {f : OpenPartialHomeomorph M H} (hfSource : x ∈ f.source) :
    (I.IsBoundaryPoint x ↔ I (f x) ∈ frontier (range I)) := by
  apply not_iff_not.mp
  apply Iff.trans <| Iff.symm <| I.isInteriorPoint_iff_not_isBoundaryPoint x
  obtain hInt := isInteriorPoint_iff_any_chart I hfSource
  rw [← self_sdiff_frontier] at hInt
  constructor <;> intro hx
  · exact notMem_of_mem_sdiff <| hInt.mp hx
  · exact hInt.mpr <| mem_sdiff_of_mem (mem_range_self (f x)) hx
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

/- ClassificationOfSurfaces.Surface -/
section
open scoped Manifold
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
class ChartBoundaryInvariant (S : Type*) [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] where
  chartAt_extend_mem_frontier_target_of_boundary :
    ∀ (x : S) {y : S},
      y ∈ (chartAt (EuclideanHalfSpace 2) x).source →
      y ∈ (modelWithCornersEuclideanHalfSpace 2).boundary S →
      (chartAt (EuclideanHalfSpace 2) x).extend (modelWithCornersEuclideanHalfSpace 2) y ∈
        frontier
          (((chartAt (EuclideanHalfSpace 2) x).extend
            (modelWithCornersEuclideanHalfSpace 2)).target)
section EvalHypotheses
variable (S : Type*) [TopologicalSpace S]
variable [T2Space S] [ConnectedSpace S] [CompactSpace S]
variable [ChartedSpace (EuclideanHalfSpace 2) S]
variable [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S]
end EvalHypotheses
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.BoundaryInvariant -/
section
open scoped Manifold
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
open InvarianceOfDomain Set
instance chartBoundaryInvariant_of_invarianceOfDomain
    (S : Type*) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] :
    ChartBoundaryInvariant S where
  chartAt_extend_mem_frontier_target_of_boundary := by
    intro x y hySource hyBoundary
    let I := modelWithCornersEuclideanHalfSpace 2
    let f := chartAt (EuclideanHalfSpace 2) x
    change f.extend I y ∈ frontier (f.extend I).target
    have hyFrontierRange : f.extend I y ∈ frontier (Set.range I) := by
      exact (isBoundaryPoint_iff_any_chart I (f := f) hySource).mp hyBoundary
    have hyTarget : f.extend I y ∈ (f.extend I).target := by
      apply (f.extend I).map_source
      rwa [f.extend_source]
    apply (mem_frontier_iff_notMem_interior hyTarget).2
    intro hyInterior
    have hyNotInteriorRange : f.extend I y ∉ interior (Set.range I) :=
      (mem_frontier_iff_notMem_interior (Set.mem_range_self (f y))).1 hyFrontierRange
    exact hyNotInteriorRange (f.interior_extend_target_subset_interior_range hyInterior)
def reflectAcrossHalfPlaneBoundary (p : Moise.Plane) : Moise.Plane :=
  WithLp.toLp 2 (fun i => if i = 0 then -p i else p i)
def foldPlaneToHalfSpace (p : Moise.Plane) : EuclideanHalfSpace 2 :=
  ⟨WithLp.toLp 2 (fun i => if i = 0 then |p i| else p i), by simp⟩
theorem continuous_foldPlaneToHalfSpace :
    Continuous foldPlaneToHalfSpace := by
  unfold foldPlaneToHalfSpace
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.mk_one, one_ne_zero] <;>
    fun_prop
theorem norm_foldPlaneToHalfSpace (p : Moise.Plane) :
    ‖(foldPlaneToHalfSpace p).1‖ = ‖p‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  fin_cases i <;> simp [foldPlaneToHalfSpace]
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.ChartExtraction -/
section
open scoped Manifold
open Topology
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
open InvarianceOfDomain
def HalfPlaneSet : Set Plane :=
  {v : Plane | 0 ≤ v 0}
theorem continuous_coordZero : Continuous fun v : Plane => v 0 :=
  PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) (0 : Fin 2)
theorem isOpen_posCoord : IsOpen {v : Plane | 0 < v 0} :=
  isOpen_lt continuous_const continuous_coordZero
section Recenter
noncomputable def recenter (p : Plane) (ε : ℝ) (hε : ε ≠ 0) : Plane ≃ₜ Plane :=
  (Homeomorph.addRight (-p)).trans (Homeomorph.smulOfNeZero ε⁻¹ (inv_ne_zero hε))
variable {p : Plane} {ε : ℝ}
theorem recenter_apply (hε : ε ≠ 0) (v : Plane) :
    recenter p ε hε v = ε⁻¹ • (v + -p) := rfl
theorem recenter_dist (hε : 0 < ε) (v : Plane) :
    dist (recenter p ε hε.ne' v) 0 = ε⁻¹ * dist v p := by
  rw [recenter_apply, dist_eq_norm, dist_eq_norm, sub_zero, ← sub_eq_add_neg, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos hε]
theorem recenter_mem_ball_iff (hε : 0 < ε) {v : Plane} :
    recenter p ε hε.ne' v ∈ Metric.ball 0 1 ↔ v ∈ Metric.ball p ε := by
  rw [Metric.mem_ball, Metric.mem_ball, recenter_dist hε, inv_mul_lt_iff₀ hε, mul_one]
theorem recenter_mem_closedBall_iff (hε : 0 < ε) {v : Plane} :
    recenter p ε hε.ne' v ∈ Metric.closedBall 0 (1 / 2) ↔
      v ∈ Metric.closedBall p (ε / 2) := by
  rw [Metric.mem_closedBall, Metric.mem_closedBall, recenter_dist hε,
    inv_mul_le_iff₀ hε]
  constructor <;> intro h <;> linarith
theorem recenter_coordZero (hε : ε ≠ 0) (v : Plane) :
    recenter p ε hε v 0 = ε⁻¹ * (v 0 - p 0) := by
  rw [recenter_apply, sub_eq_add_neg]
  simp
  ring
theorem recenter_mem_halfPlane_iff (hε : 0 < ε) (hp : p 0 = 0) {v : Plane} :
    recenter p ε hε.ne' v ∈ HalfPlaneSet ↔ v ∈ HalfPlaneSet := by
  simp only [HalfPlaneSet, Set.mem_setOf_eq, recenter_coordZero, hp, sub_zero]
  constructor
  · intro h
    by_contra hneg
    rw [not_le] at hneg
    nlinarith [inv_pos.mpr hε]
  · intro h
    positivity
end Recenter
section HalfSpacePlumbing
theorem coordZero_eq_zero_of_mem_frontier {V : Set Plane} (hV : IsOpen V)
    {z : Plane} (hzmem : z ∈ V ∩ HalfPlaneSet) (hz : z ∈ frontier (V ∩ HalfPlaneSet)) :
    z 0 = 0 := by
  by_contra hne
  have hz0 : (0 : ℝ) ≤ z 0 := hzmem.2
  have hpos : 0 < z 0 := lt_of_le_of_ne hz0 (Ne.symm hne)
  have hopen : IsOpen (V ∩ {v : Plane | 0 < v 0}) := hV.inter isOpen_posCoord
  have hsub : V ∩ {v : Plane | 0 < v 0} ⊆ V ∩ HalfPlaneSet := by
    rintro v ⟨hv, hv0⟩
    exact ⟨hv, show (0 : ℝ) ≤ v 0 from le_of_lt hv0⟩
  have hzint : z ∈ interior (V ∩ HalfPlaneSet) :=
    interior_mono hsub (hopen.subset_interior_iff.mpr subset_rfl ⟨hzmem.1, hpos⟩)
  exact (hz.2 hzint).elim
end HalfSpacePlumbing
inductive ChartKind where
  | disk
  | halfDisk
deriving DecidableEq, Repr
def ChartKind.modelRegion : ChartKind → Set Plane
  | .disk => Metric.ball 0 1
  | .halfDisk => {x ∈ Metric.ball 0 1 | 0 ≤ x 0}
def ChartKind.modelCore : ChartKind → Set Plane
  | .disk => Metric.closedBall 0 (1 / 2)
  | .halfDisk => {x ∈ Metric.closedBall 0 (1 / 2) | 0 ≤ x 0}
structure MoiseChart (S : Type*) [TopologicalSpace S] where
  kind : ChartKind
  domain : Set S
  isOpen_domain : IsOpen domain
  chart : domain ≃ₜ kind.modelRegion
namespace MoiseChart
variable {S : Type*} [TopologicalSpace S] (c : MoiseChart S)
def core : Set S :=
  Subtype.val '' (c.chart ⁻¹' {p : c.kind.modelRegion | (p : Plane) ∈ c.kind.modelCore})
theorem core_subset_domain : c.core ⊆ c.domain := by
  rintro x ⟨p, -, rfl⟩
  exact p.2
theorem mem_core_iff {s : S} :
    s ∈ c.core ↔ ∃ hs : s ∈ c.domain, ((c.chart ⟨s, hs⟩ : Plane) ∈ c.kind.modelCore) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, by simpa using hy⟩
  · rintro ⟨hs, h⟩
    exact ⟨⟨s, hs⟩, h, rfl⟩
end MoiseChart
section Extraction
open scoped Manifold
variable (S : Type*) [TopologicalSpace S]
variable [ChartedSpace (EuclideanHalfSpace 2) S]
def MoiseChart.BoundaryFaithful {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] (c : MoiseChart S) : Prop :=
  (c.kind = ChartKind.disk →
    ∀ y ∈ c.domain, y ∉ (modelWithCornersEuclideanHalfSpace 2).boundary S) ∧
  (c.kind = ChartKind.halfDisk →
    ∀ y (hy : y ∈ c.domain),
      y ∈ (modelWithCornersEuclideanHalfSpace 2).boundary S ↔
        ((c.chart ⟨y, hy⟩ : Plane) 0 = 0))
theorem chartImage_eq_inter (x : S) :
    Subtype.val '' (chartAt (EuclideanHalfSpace 2) x).target =
      ((modelWithCornersEuclideanHalfSpace 2).symm ⁻¹'
          (chartAt (EuclideanHalfSpace 2) x).target) ∩ HalfPlaneSet := by
  have h1 := (chartAt (EuclideanHalfSpace 2) x).extend_target
    (I := modelWithCornersEuclideanHalfSpace 2)
  have h2 := (chartAt (EuclideanHalfSpace 2) x).extend_target'
    (I := modelWithCornersEuclideanHalfSpace 2)
  have hval : (modelWithCornersEuclideanHalfSpace 2) ''
      (chartAt (EuclideanHalfSpace 2) x).target =
        Subtype.val '' (chartAt (EuclideanHalfSpace 2) x).target := rfl
  have hrange : Set.range (modelWithCornersEuclideanHalfSpace 2) = HalfPlaneSet :=
    range_modelWithCornersEuclideanHalfSpace 2
  rw [← hval, ← h2, h1, hrange]
theorem chartImage_mem_nhds_of_coord_pos (x : S)
    (hpt : (0 : ℝ) <
      (((chartAt (EuclideanHalfSpace 2) x) x)).1 0) :
    Subtype.val '' (chartAt (EuclideanHalfSpace 2) x).target ∈
      𝓝 ((((chartAt (EuclideanHalfSpace 2) x) x)).1) := by
  have hxsource : x ∈ (chartAt (EuclideanHalfSpace 2) x).source :=
    mem_chart_source (EuclideanHalfSpace 2) x
  have hptE : (((chartAt (EuclideanHalfSpace 2) x) x)).1 ∈
      Subtype.val '' (chartAt (EuclideanHalfSpace 2) x).target :=
    ⟨_, (chartAt (EuclideanHalfSpace 2) x).map_source hxsource, rfl⟩
  rw [chartImage_eq_inter] at hptE ⊢
  have hVopen : IsOpen ((modelWithCornersEuclideanHalfSpace 2).symm ⁻¹'
      (chartAt (EuclideanHalfSpace 2) x).target) :=
    (chartAt (EuclideanHalfSpace 2) x).open_target.preimage
      (modelWithCornersEuclideanHalfSpace 2).continuous_symm
  have hH : HalfPlaneSet ∈
      𝓝 ((((chartAt (EuclideanHalfSpace 2) x) x)).1) :=
    Filter.mem_of_superset (isOpen_posCoord.mem_nhds hpt) fun v hv =>
      show (0 : ℝ) ≤ v 0 from le_of_lt hv
  exact Filter.inter_mem (hVopen.mem_nhds hptE.1) hH
theorem chartImage_mem_nhdsWithin (x : S) :
    Subtype.val '' (chartAt (EuclideanHalfSpace 2) x).target ∈
      𝓝[HalfPlaneSet] (((chartAt (EuclideanHalfSpace 2) x) x).1) := by
  have hxsource : x ∈ (chartAt (EuclideanHalfSpace 2) x).source :=
    mem_chart_source (EuclideanHalfSpace 2) x
  have hptE : (((chartAt (EuclideanHalfSpace 2) x) x)).1 ∈
      Subtype.val '' (chartAt (EuclideanHalfSpace 2) x).target :=
    ⟨_, (chartAt (EuclideanHalfSpace 2) x).map_source hxsource, rfl⟩
  rw [chartImage_eq_inter] at hptE ⊢
  have hVopen : IsOpen ((modelWithCornersEuclideanHalfSpace 2).symm ⁻¹'
      (chartAt (EuclideanHalfSpace 2) x).target) :=
    (chartAt (EuclideanHalfSpace 2) x).open_target.preimage
      (modelWithCornersEuclideanHalfSpace 2).continuous_symm
  exact mem_nhdsWithin.mpr ⟨_, hVopen, hptE.1, subset_rfl⟩
theorem coordZero_of_boundary (x : S) {y : S}
    (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x).source)
    (hybd : y ∈ (modelWithCornersEuclideanHalfSpace 2).boundary S) :
    (((chartAt (EuclideanHalfSpace 2) x) y)).1 0 = 0 := by
  have hcbi := ChartBoundaryInvariant.chartAt_extend_mem_frontier_target_of_boundary
    (S := S) x hy hybd
  have hmem : ((chartAt (EuclideanHalfSpace 2) x).extend
      (modelWithCornersEuclideanHalfSpace 2)) y ∈
        ((chartAt (EuclideanHalfSpace 2) x).extend
          (modelWithCornersEuclideanHalfSpace 2)).target := by
    apply PartialEquiv.map_source
    rw [(chartAt (EuclideanHalfSpace 2) x).extend_source
      (I := modelWithCornersEuclideanHalfSpace 2)]
    exact hy
  have htarget_eq : ((chartAt (EuclideanHalfSpace 2) x).extend
      (modelWithCornersEuclideanHalfSpace 2)).target =
        ((modelWithCornersEuclideanHalfSpace 2).symm ⁻¹'
          (chartAt (EuclideanHalfSpace 2) x).target) ∩ HalfPlaneSet := by
    rw [(chartAt (EuclideanHalfSpace 2) x).extend_target
      (I := modelWithCornersEuclideanHalfSpace 2),
      range_modelWithCornersEuclideanHalfSpace]
    rfl
  have hVopen : IsOpen ((modelWithCornersEuclideanHalfSpace 2).symm ⁻¹'
      (chartAt (EuclideanHalfSpace 2) x).target) :=
    (chartAt (EuclideanHalfSpace 2) x).open_target.preimage
      (modelWithCornersEuclideanHalfSpace 2).continuous_symm
  rw [htarget_eq] at hmem hcbi
  exact coordZero_eq_zero_of_mem_frontier hVopen hmem hcbi
theorem exists_moiseChart_of_coord_pos (x : S)
    (hpt : (0 : ℝ) <
      (((chartAt (EuclideanHalfSpace 2) x) x)).1 0) :
    ∃ c : MoiseChart S, c.BoundaryFaithful ∧ c.core ∈ 𝓝 x := by
  classical
  have hxsource : x ∈ (chartAt (EuclideanHalfSpace 2) x).source :=
    mem_chart_source (EuclideanHalfSpace 2) x
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (chartImage_mem_nhds_of_coord_pos S x hpt)
      (isOpen_posCoord.mem_nhds hpt))
  set pt : Plane := (((chartAt (EuclideanHalfSpace 2) x) x)).1
    with hptdef
  set domain : Set S := (chartAt (EuclideanHalfSpace 2) x).source ∩
      (chartAt (EuclideanHalfSpace 2) x) ⁻¹' (Subtype.val ⁻¹' Metric.ball pt ε) with hdomdef
  have hdomOpen : IsOpen domain :=
    (chartAt (EuclideanHalfSpace 2) x).isOpen_inter_preimage
      (Metric.isOpen_ball.preimage continuous_subtype_val)
  have hdom_sub : domain ⊆ (chartAt (EuclideanHalfSpace 2) x).source := Set.inter_subset_left
  set f : domain → Plane := fun y =>
    recenter pt ε hε.ne'
      (((chartAt (EuclideanHalfSpace 2) x) y.1)).1 with hfdef
  have hf_emb : Topology.IsEmbedding f := by
    have hcomp := ((recenter pt ε hε.ne').isEmbedding.comp
      (Topology.IsEmbedding.subtypeVal.comp
        (Topology.IsEmbedding.subtypeVal.comp
          ((chartAt (EuclideanHalfSpace 2) x).toHomeomorphSourceTarget.isEmbedding.comp
            (Topology.IsEmbedding.inclusion hdom_sub)))))
    convert hcomp using 1
    funext y
    simp [hfdef, Function.comp]
  have hrange : Set.range f = Metric.ball 0 1 := by
    ext w
    constructor
    · rintro ⟨y, rfl⟩
      exact (recenter_mem_ball_iff hε).mpr y.2.2
    · intro hw
      have hv : recenter pt ε hε.ne' ((recenter pt ε hε.ne').symm w) ∈ Metric.ball 0 1 := by
        rw [Homeomorph.apply_symm_apply]
        exact hw
      have hvball : (recenter pt ε hε.ne').symm w ∈ Metric.ball pt ε :=
        (recenter_mem_ball_iff hε).mp hv
      obtain ⟨⟨u, hu_target, hu_val⟩, -⟩ := hball hvball
      have hy0source : (chartAt (EuclideanHalfSpace 2) x).symm u ∈
          (chartAt (EuclideanHalfSpace 2) x).source :=
        (chartAt (EuclideanHalfSpace 2) x).map_target hu_target
      have hy0img : (chartAt (EuclideanHalfSpace 2) x)
          ((chartAt (EuclideanHalfSpace 2) x).symm u) = u :=
        (chartAt (EuclideanHalfSpace 2) x).right_inv hu_target
      have hy0dom : (chartAt (EuclideanHalfSpace 2) x).symm u ∈ domain := by
        refine ⟨hy0source, ?_⟩
        change ((chartAt (EuclideanHalfSpace 2) x)
          ((chartAt (EuclideanHalfSpace 2) x).symm u) : EuclideanHalfSpace 2) ∈
            Subtype.val ⁻¹' Metric.ball pt ε
        rw [hy0img]
        change u.1 ∈ Metric.ball pt ε
        rw [hu_val]
        exact hvball
      refine ⟨⟨_, hy0dom⟩, ?_⟩
      change recenter pt ε hε.ne'
        (((chartAt (EuclideanHalfSpace 2) x)
          ((chartAt (EuclideanHalfSpace 2) x).symm u))).1 = w
      rw [hy0img, hu_val]
      exact (recenter pt ε hε.ne').apply_symm_apply w
  refine ⟨⟨ChartKind.disk, domain, hdomOpen,
    hf_emb.toHomeomorph.trans (Homeomorph.setCongr hrange)⟩, ⟨?_, ?_⟩, ?_⟩
  ·
    intro _ y hydom hybd
    have h0 := coordZero_of_boundary S x (hdom_sub hydom) hybd
    obtain ⟨-, hpos⟩ := hball hydom.2
    exact absurd h0 (ne_of_gt hpos)
  ·
    intro hk
    simp at hk
  ·
    have hNopen : IsOpen ((chartAt (EuclideanHalfSpace 2) x).source ∩
        (chartAt (EuclideanHalfSpace 2) x) ⁻¹' (Subtype.val ⁻¹' Metric.ball pt (ε / 2))) :=
      (chartAt (EuclideanHalfSpace 2) x).isOpen_inter_preimage
        (Metric.isOpen_ball.preimage continuous_subtype_val)
    have hxN : x ∈ (chartAt (EuclideanHalfSpace 2) x).source ∩
        (chartAt (EuclideanHalfSpace 2) x) ⁻¹' (Subtype.val ⁻¹' Metric.ball pt (ε / 2)) := by
      refine ⟨hxsource, ?_⟩
      change pt ∈ Metric.ball pt (ε / 2)
      exact Metric.mem_ball_self (by positivity)
    refine Filter.mem_of_superset (hNopen.mem_nhds hxN) ?_
    intro s hs
    rw [MoiseChart.mem_core_iff]
    have hsdom : s ∈ domain :=
      ⟨hs.1, Metric.ball_subset_ball (by linarith) hs.2⟩
    refine ⟨hsdom, ?_⟩
    change f ⟨s, hsdom⟩ ∈ ChartKind.disk.modelCore
    exact (recenter_mem_closedBall_iff hε).mpr (Metric.ball_subset_closedBall hs.2)
theorem exists_moiseChart_of_coord_zero (x : S)
    (hpt : (((chartAt (EuclideanHalfSpace 2) x) x)).1 0 = 0) :
    ∃ c : MoiseChart S, c.BoundaryFaithful ∧ c.core ∈ 𝓝 x := by
  classical
  have hxsource : x ∈ (chartAt (EuclideanHalfSpace 2) x).source :=
    mem_chart_source (EuclideanHalfSpace 2) x
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp (chartImage_mem_nhdsWithin S x)
  set pt : Plane := (((chartAt (EuclideanHalfSpace 2) x) x)).1
    with hptdef
  set domain : Set S := (chartAt (EuclideanHalfSpace 2) x).source ∩
      (chartAt (EuclideanHalfSpace 2) x) ⁻¹' (Subtype.val ⁻¹' Metric.ball pt ε) with hdomdef
  have hdomOpen : IsOpen domain :=
    (chartAt (EuclideanHalfSpace 2) x).isOpen_inter_preimage
      (Metric.isOpen_ball.preimage continuous_subtype_val)
  have hdom_sub : domain ⊆ (chartAt (EuclideanHalfSpace 2) x).source := Set.inter_subset_left
  set f : domain → Plane := fun y =>
    recenter pt ε hε.ne'
      (((chartAt (EuclideanHalfSpace 2) x) y.1)).1 with hfdef
  have hf_emb : Topology.IsEmbedding f := by
    have hcomp := ((recenter pt ε hε.ne').isEmbedding.comp
      (Topology.IsEmbedding.subtypeVal.comp
        (Topology.IsEmbedding.subtypeVal.comp
          ((chartAt (EuclideanHalfSpace 2) x).toHomeomorphSourceTarget.isEmbedding.comp
            (Topology.IsEmbedding.inclusion hdom_sub)))))
    convert hcomp using 1
    funext y
    simp [hfdef, Function.comp]
  have hrange : Set.range f = ChartKind.halfDisk.modelRegion := by
    ext w
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨(recenter_mem_ball_iff hε).mpr y.2.2, ?_⟩
      have hyH : (((chartAt (EuclideanHalfSpace 2) x) y.1)).1 ∈
          HalfPlaneSet :=
        ((chartAt (EuclideanHalfSpace 2) x) y.1).2
      exact (recenter_mem_halfPlane_iff hε hpt).mpr hyH
    · rintro ⟨hw1, hw0⟩
      have hv : recenter pt ε hε.ne' ((recenter pt ε hε.ne').symm w) = w :=
        (recenter pt ε hε.ne').apply_symm_apply w
      have hvball : (recenter pt ε hε.ne').symm w ∈ Metric.ball pt ε := by
        apply (recenter_mem_ball_iff hε).mp
        rw [hv]
        exact hw1
      have hvH : (recenter pt ε hε.ne').symm w ∈ HalfPlaneSet := by
        apply (recenter_mem_halfPlane_iff hε hpt).mp
        rw [hv]
        exact hw0
      obtain ⟨u, hu_target, hu_val⟩ := hball ⟨hvball, hvH⟩
      have hy0source : (chartAt (EuclideanHalfSpace 2) x).symm u ∈
          (chartAt (EuclideanHalfSpace 2) x).source :=
        (chartAt (EuclideanHalfSpace 2) x).map_target hu_target
      have hy0img : (chartAt (EuclideanHalfSpace 2) x)
          ((chartAt (EuclideanHalfSpace 2) x).symm u) = u :=
        (chartAt (EuclideanHalfSpace 2) x).right_inv hu_target
      have hy0dom : (chartAt (EuclideanHalfSpace 2) x).symm u ∈ domain := by
        refine ⟨hy0source, ?_⟩
        change ((chartAt (EuclideanHalfSpace 2) x)
          ((chartAt (EuclideanHalfSpace 2) x).symm u) : EuclideanHalfSpace 2) ∈
            Subtype.val ⁻¹' Metric.ball pt ε
        rw [hy0img]
        change u.1 ∈ Metric.ball pt ε
        rw [hu_val]
        exact hvball
      refine ⟨⟨_, hy0dom⟩, ?_⟩
      change recenter pt ε hε.ne'
        (((chartAt (EuclideanHalfSpace 2) x)
          ((chartAt (EuclideanHalfSpace 2) x).symm u))).1 = w
      rw [hy0img, hu_val]
      exact (recenter pt ε hε.ne').apply_symm_apply w
  refine ⟨⟨ChartKind.halfDisk, domain, hdomOpen,
    hf_emb.toHomeomorph.trans (Homeomorph.setCongr hrange)⟩, ⟨?_, ?_⟩, ?_⟩
  ·
    intro hk
    simp at hk
  ·
    intro _ y hydom
    constructor
    · intro hybd
      have h0 := coordZero_of_boundary S x (hdom_sub hydom) hybd
      change (f ⟨y, hydom⟩) 0 = 0
      rw [hfdef]
      simp only [recenter_coordZero, hpt, sub_zero]
      rw [h0]
      ring
    · intro hline
      have h0 :
          (((chartAt (EuclideanHalfSpace 2) x) y)).1 0 = 0 := by
        change (f ⟨y, hydom⟩) 0 = 0 at hline
        rw [hfdef] at hline
        simp only [recenter_coordZero, hpt, sub_zero] at hline
        exact (mul_eq_zero.mp hline).resolve_left (inv_ne_zero hε.ne')
      apply
        (isBoundaryPoint_iff_any_chart
          (M := S) (modelWithCornersEuclideanHalfSpace 2)
          (f := chartAt (EuclideanHalfSpace 2) x)
          (hdom_sub hydom)).mpr
      rw [frontier_range_modelWithCornersEuclideanHalfSpace]
      exact h0.symm
  ·
    have hNopen : IsOpen ((chartAt (EuclideanHalfSpace 2) x).source ∩
        (chartAt (EuclideanHalfSpace 2) x) ⁻¹' (Subtype.val ⁻¹' Metric.ball pt (ε / 2))) :=
      (chartAt (EuclideanHalfSpace 2) x).isOpen_inter_preimage
        (Metric.isOpen_ball.preimage continuous_subtype_val)
    have hxN : x ∈ (chartAt (EuclideanHalfSpace 2) x).source ∩
        (chartAt (EuclideanHalfSpace 2) x) ⁻¹' (Subtype.val ⁻¹' Metric.ball pt (ε / 2)) := by
      refine ⟨hxsource, ?_⟩
      change pt ∈ Metric.ball pt (ε / 2)
      exact Metric.mem_ball_self (by positivity)
    refine Filter.mem_of_superset (hNopen.mem_nhds hxN) ?_
    intro s hs
    rw [MoiseChart.mem_core_iff]
    have hsdom : s ∈ domain :=
      ⟨hs.1, Metric.ball_subset_ball (by linarith) hs.2⟩
    refine ⟨hsdom, ?_⟩
    change f ⟨s, hsdom⟩ ∈ ChartKind.halfDisk.modelCore
    refine ⟨(recenter_mem_closedBall_iff hε).mpr (Metric.ball_subset_closedBall hs.2), ?_⟩
    have hsH : (((chartAt (EuclideanHalfSpace 2) x) s)).1 ∈
        HalfPlaneSet :=
      ((chartAt (EuclideanHalfSpace 2) x) s).2
    exact (recenter_mem_halfPlane_iff hε hpt).mpr hsH
theorem exists_moiseChart_core_mem_nhds (x : S) :
    ∃ c : MoiseChart S, c.BoundaryFaithful ∧ c.core ∈ 𝓝 x := by
  rcases lt_or_eq_of_le
      (((chartAt (EuclideanHalfSpace 2) x) x : EuclideanHalfSpace 2)).2 with h | h
  · exact exists_moiseChart_of_coord_pos S x h
  · exact exists_moiseChart_of_coord_zero S x h.symm
end Extraction
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.IntrinsicComplex -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
structure IntrinsicTwoComplex where
  Vertex : Type
  [vertexFintype : Fintype Vertex]
  [vertexDecidableEq : DecidableEq Vertex]
  faces : Finset (Finset Vertex)
  faces_card : ∀ t ∈ faces, t.card = 3
instance (T : IntrinsicTwoComplex) : Fintype T.Vertex := T.vertexFintype
instance (T : IntrinsicTwoComplex) : DecidableEq T.Vertex := T.vertexDecidableEq
namespace IntrinsicTwoComplex
variable (K : IntrinsicTwoComplex)
abbrev realization : Type :=
  GeometricRealization K.Vertex K.faces
def faceCarrier (t : Finset K.Vertex) : Set K.realization :=
  {x | ∀ v ∉ t, x.1 v = 0}
abbrev restrictFaces (p : Finset K.Vertex → Prop) [DecidablePred p] : IntrinsicTwoComplex where
  Vertex := K.Vertex
  faces := K.faces.filter p
  faces_card := by
    intro t ht
    exact K.faces_card t (Finset.mem_filter.mp ht).1
def restrictFacesInclusion (p : Finset K.Vertex → Prop) [DecidablePred p] :
    (K.restrictFaces p).realization → K.realization :=
  fun x => ⟨x.1, x.2.1, by
    rcases x.2.2 with ⟨t, ht, hxt⟩
    exact ⟨t, (Finset.mem_filter.mp ht).1, hxt⟩⟩
@[simp] theorem restrictFacesInclusion_val (p : Finset K.Vertex → Prop) [DecidablePred p]
    (x : (K.restrictFaces p).realization) :
    (K.restrictFacesInclusion p x).1 = x.1 := rfl
theorem isEmbedding_restrictFacesInclusion (p : Finset K.Vertex → Prop) [DecidablePred p] :
    _root_.Topology.IsEmbedding (K.restrictFacesInclusion p) := by
  constructor
  · apply _root_.Topology.IsInducing.of_comp
      (Continuous.subtype_mk continuous_subtype_val _)
      continuous_subtype_val
    have hsub : _root_.Topology.IsInducing
        ((↑) : (K.restrictFaces p).realization → ((K.restrictFaces p).Vertex → ℝ)) :=
      _root_.Topology.IsEmbedding.subtypeVal.isInducing
    simpa only [Function.comp_def, restrictFacesInclusion_val] using hsub
  · intro x y hxy
    exact Subtype.ext (congrArg (fun z : K.realization => z.1) hxy)
abbrev Face : Type := {t : Finset K.Vertex // t ∈ K.faces}
abbrev UsedVertex : Type := {v : K.Vertex // ∃ t ∈ K.faces, v ∈ t}
noncomputable def usedVertexParent (v : K.UsedVertex) : Finset K.Vertex :=
  Classical.choose v.2
theorem usedVertexParent_mem (v : K.UsedVertex) : K.usedVertexParent v ∈ K.faces :=
  (Classical.choose_spec v.2).1
theorem usedVertex_mem_parent (v : K.UsedVertex) : v.1 ∈ K.usedVertexParent v :=
  (Classical.choose_spec v.2).2
noncomputable def vertexPoint (v : K.UsedVertex) : K.realization :=
  ⟨Pi.single v.1 1, single_mem_stdSimplex ℝ v.1, by
    refine ⟨K.usedVertexParent v, K.usedVertexParent_mem v, ?_⟩
    intro w hw
    have hwv : w ≠ v.1 := by
      intro h
      subst w
      exact hw (K.usedVertex_mem_parent v)
    simp [hwv]⟩
theorem faceCarrier_inter (s t : Finset K.Vertex) :
    K.faceCarrier s ∩ K.faceCarrier t = K.faceCarrier (s ∩ t) := by
  ext x
  constructor
  · rintro ⟨hs, ht⟩ v hv
    simp only [Finset.mem_inter, not_and_or] at hv
    exact hv.elim (hs v) (ht v)
  · intro hst
    constructor
    · intro v hv
      exact hst v (by simp [hv])
    · intro v hv
      exact hst v (by simp [hv])
theorem faceCarrier_empty : K.faceCarrier ∅ = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hsum := x.2.1.2
  have hzero : ∀ v, x.1 v = 0 := by
    intro v
    exact hx v (Finset.notMem_empty v)
  simp_rw [hzero] at hsum
  norm_num at hsum
theorem eq_vertexPoint_of_mem_faceCarrier_singleton
    (v : K.UsedVertex) (x : K.realization)
    (hx : x ∈ K.faceCarrier ({v.1} : Finset K.Vertex)) :
    x = K.vertexPoint v := by
  have hxv : x.1 v.1 = 1 := by
    have hsum := x.2.1.2
    rw [Finset.sum_eq_single v.1] at hsum
    · exact hsum
    · intro w _ hwv
      exact hx w (by simp [hwv])
    · intro hv
      exact False.elim (hv (Finset.mem_univ v.1))
  apply Subtype.ext
  funext w
  by_cases hwv : w = v.1
  · subst w
    simp [vertexPoint, hxv]
  · simp [vertexPoint, hwv, hx w (by simp [hwv])]
theorem exists_eq_vertexPoint_of_mem_faceCarrier_of_card_le_one
    (t : K.Face) {s : Finset K.Vertex} (hst : s ⊆ t.1)
    (hcard : s.card ≤ 1) {x : K.realization}
    (hx : x ∈ K.faceCarrier s) :
    ∃ v : K.UsedVertex, x = K.vertexPoint v := by
  have hsNonempty : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hs
    subst s
    rw [K.faceCarrier_empty] at hx
    exact hx
  have hsCard : s.card = 1 := by
    have := Finset.card_pos.mpr hsNonempty
    omega
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hsCard
  have hvt : v ∈ t.1 := hst (by simp)
  let vUsed : K.UsedVertex := ⟨v, t.1, t.2, hvt⟩
  exact ⟨vUsed, K.eq_vertexPoint_of_mem_faceCarrier_singleton vUsed x (by
    simpa [vUsed] using hx)⟩
namespace Subdivision
end Subdivision
namespace IsPLMap
end IsPLMap
namespace PLHomeomorph
end PLHomeomorph
end IntrinsicTwoComplex
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.LocallyFiniteTriangulation -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
def extendFaceCoordinates {V : Type*} [DecidableEq V] (t : Finset V)
    (x : stdSimplex ℝ {v // v ∈ t}) : V → ℝ :=
  fun v ↦ if hv : v ∈ t then x ⟨v, hv⟩ else 0
@[simp] theorem extendFaceCoordinates_of_mem {V : Type*} [DecidableEq V]
    (t : Finset V) (x : stdSimplex ℝ {v // v ∈ t}) {v : V} (hv : v ∈ t) :
    extendFaceCoordinates t x v = x ⟨v, hv⟩ := by
  simp [extendFaceCoordinates, hv]
@[simp] theorem extendFaceCoordinates_of_notMem {V : Type*} [DecidableEq V]
    (t : Finset V) (x : stdSimplex ℝ {v // v ∈ t}) {v : V} (hv : v ∉ t) :
    extendFaceCoordinates t x v = 0 := by
  simp [extendFaceCoordinates, hv]
end Moise
namespace TriangleFamily
variable {A B : Type*} [DecidableEq A] [DecidableEq B]
end TriangleFamily
namespace Moise
namespace LocallyFiniteTriangleComplex
end LocallyFiniteTriangleComplex
namespace IntrinsicTwoComplex
variable (K : IntrinsicTwoComplex)
noncomputable def faceStandardMap (t : K.Face)
    (x : stdSimplex ℝ {v // v ∈ t.1}) : K.realization := by
  let x0 : stdSimplex ℝ K.Vertex := stdSimplex.map Subtype.val x
  have hxSupport : ∀ v ∉ t.1, x0 v = 0 := by
    intro v hv
    simp only [x0, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    have hempty :
        Finset.univ.filter (fun w : {w // w ∈ t.1} ↦ w.1 = v) = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      exact fun hw ↦ hv (hw ▸ w.2)
    rw [hempty]
    simp
  exact ⟨x0, x0.2, ⟨t.1, t.2, hxSupport⟩⟩
theorem faceStandardMap_val (t : K.Face)
    (x : stdSimplex ℝ {v // v ∈ t.1}) :
    (K.faceStandardMap t x).1 = extendFaceCoordinates t.1 x := by
  funext v
  by_cases hv : v ∈ t.1
  · let w : {w // w ∈ t.1} := ⟨v, hv⟩
    change (stdSimplex.map Subtype.val x : K.Vertex → ℝ) v = _
    rw [extendFaceCoordinates_of_mem t.1 x hv]
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    have hfilter :
        Finset.univ.filter (fun q : {q // q ∈ t.1} ↦ q.1 = v) = {w} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · exact fun h ↦ Subtype.ext h
      · exact fun h ↦ congrArg Subtype.val h
    rw [hfilter]
    simp [w]
  · change (stdSimplex.map Subtype.val x : K.Vertex → ℝ) v = _
    rw [extendFaceCoordinates_of_notMem t.1 x hv]
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    have hempty :
        Finset.univ.filter (fun w : {w // w ∈ t.1} ↦ w.1 = v) = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      exact fun hw ↦ hv (hw ▸ w.2)
    rw [hempty]
    simp
end IntrinsicTwoComplex
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.AdaptiveOpenComplex -/
section
open scoped BigOperators
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
namespace IntrinsicTwoComplex
variable (K : IntrinsicTwoComplex) (U : Set K.realization)
noncomputable def faceCenterSimplex (t : K.Face) :
    stdSimplex ℝ {v // v ∈ t.1} := by
  let x : {v // v ∈ t.1} → ℝ := fun _ ↦ 1 / 3
  refine ⟨x, ?_, ?_⟩
  · intro v
    dsimp only [x]
    norm_num
  · change ∑ _ : {v // v ∈ t.1}, (1 / 3 : ℝ) = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      K.faces_card t.1 t.2]
    norm_num
end IntrinsicTwoComplex
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.IntrinsicMarkedFan -/
section
open scoped BigOperators
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
namespace IntrinsicTwoComplex
variable (K : IntrinsicTwoComplex)
namespace EdgeMarking
end EdgeMarking
noncomputable def faceCenter (t : K.Face) : K.realization :=
  K.faceStandardMap t (K.faceCenterSimplex t)
theorem faceCenter_mem_faceCarrier (t : K.Face) :
    K.faceCenter t ∈ K.faceCarrier t.1 := by
  intro v hv
  rw [faceCenter, K.faceStandardMap_val,
    extendFaceCoordinates_of_notMem t.1 _ hv]
theorem faceCenter_coordinate (t : K.Face) {v : K.Vertex} (hv : v ∈ t.1) :
    (K.faceCenter t).1 v = 1 / 3 := by
  rw [faceCenter, K.faceStandardMap_val,
    extendFaceCoordinates_of_mem t.1 _ hv]
  rfl
theorem faceCenter_ne_vertexPoint (t : K.Face) (v : K.UsedVertex) :
    K.faceCenter t ≠ K.vertexPoint v := by
  intro h
  have hcoord := congrArg (fun x : K.realization ↦ x.1 v.1) h
  by_cases hvt : v.1 ∈ t.1
  · rw [K.faceCenter_coordinate t hvt] at hcoord
    norm_num [vertexPoint] at hcoord
  · have hzero : (K.faceCenter t).1 v.1 = 0 :=
      K.faceCenter_mem_faceCarrier t v.1 hvt
    rw [hzero] at hcoord
    norm_num [vertexPoint] at hcoord
namespace EdgeMarking
end EdgeMarking
namespace EdgeMarking
end EdgeMarking
end IntrinsicTwoComplex
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.ChartInductionCore -/
section
open scoped Manifold
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
open InvarianceOfDomain
structure PartialTriangulation (S : Type*) [TopologicalSpace S] where
  Vertex : Type
  [vertexFintype : Fintype Vertex]
  [vertexDecidableEq : DecidableEq Vertex]
  faces : Finset (Finset Vertex)
  faces_card : ∀ t ∈ faces, t.card = 3
  embed : GeometricRealization Vertex faces → S
  isEmbedding : _root_.Topology.IsEmbedding embed
instance {S : Type*} [TopologicalSpace S] (T : PartialTriangulation S) : Fintype T.Vertex := T.vertexFintype
instance {S : Type*} [TopologicalSpace S] (T : PartialTriangulation S) : DecidableEq T.Vertex := T.vertexDecidableEq
namespace PartialTriangulation
variable {S : Type*} [TopologicalSpace S] (T : PartialTriangulation S)
abbrev toIntrinsic : IntrinsicTwoComplex where
  Vertex := T.Vertex
  faces := T.faces
  faces_card := T.faces_card
def support : Set S :=
  Set.range T.embed
theorem isCompact_support : IsCompact T.support :=
  isCompact_range T.isEmbedding.continuous
abbrev restrictFaces (p : Finset T.Vertex → Prop) [DecidablePred p] : PartialTriangulation S where
  Vertex := T.Vertex
  faces := T.faces.filter p
  faces_card := by
    intro t ht
    exact T.faces_card t (Finset.mem_filter.mp ht).1
  embed := T.embed ∘ T.toIntrinsic.restrictFacesInclusion p
  isEmbedding := T.isEmbedding.comp (T.toIntrinsic.isEmbedding_restrictFacesInclusion p)
theorem restrictFaces_support (p : Finset T.Vertex → Prop) [DecidablePred p] :
    (T.restrictFaces p).support =
      T.embed '' {x : T.toIntrinsic.realization |
        ∃ t ∈ T.faces, p t ∧ x ∈ T.toIntrinsic.faceCarrier t} := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    let x : T.toIntrinsic.realization := T.toIntrinsic.restrictFacesInclusion p z
    refine ⟨x, ?_, rfl⟩
    rcases z.2.2 with ⟨t, ht, hzt⟩
    exact ⟨t, (Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2, hzt⟩
  · rintro ⟨x, ⟨t, ht, hpt, hxt⟩, rfl⟩
    let z : (T.toIntrinsic.restrictFaces p).realization :=
      ⟨x.1, x.2.1, ⟨t, Finset.mem_filter.mpr ⟨ht, hpt⟩, hxt⟩⟩
    exact ⟨z, rfl⟩
end PartialTriangulation
namespace LocallyFiniteTriangleComplex
end LocallyFiniteTriangleComplex
namespace MoiseChart
variable {S : Type*} [TopologicalSpace S] (c : MoiseChart S)
end MoiseChart
namespace ChartKind
end ChartKind
namespace PartialTriangulation
variable {S : Type*} [TopologicalSpace S]
namespace PolygonalReplacementPresentation
variable {X : Type*} [TopologicalSpace X] {V : Set Plane}
end PolygonalReplacementPresentation
namespace PolygonalReplacementSourceAtlas
end PolygonalReplacementSourceAtlas
namespace PolygonalReplacementPresentation
variable {X : Type*} [TopologicalSpace X] {V : Set Plane}
end PolygonalReplacementPresentation
namespace SynchronizedPatch
variable {ι : Type*} [Fintype ι]
end SynchronizedPatch
namespace SynchronizedTarget
variable {ι : Type*} [Fintype ι]
end SynchronizedTarget
namespace RelativeSynchronizedTarget
variable {ι : Type*} [Fintype ι]
end RelativeSynchronizedTarget
open LocallyFiniteTriangleComplex PolygonalReplacementSourceAtlas RelativeSynchronizedTarget
namespace PolygonalReplacementSourceAtlas
end PolygonalReplacementSourceAtlas
end PartialTriangulation
open PartialTriangulation.RelativeSynchronizedTarget
section EvalHypotheses
variable (S : Type*) [TopologicalSpace S]
variable [T2Space S] [ConnectedSpace S] [CompactSpace S]
variable [ChartedSpace (EuclideanHalfSpace 2) S]
variable [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S]
omit [T2Space S] [ConnectedSpace S]
  [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S] in
omit [T2Space S] [ConnectedSpace S]
  [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S] in
omit [ConnectedSpace S]
  [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S] in
omit [ConnectedSpace S]
  [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S] in
open PartialTriangulation.PolygonalReplacementSourceAtlas
end EvalHypotheses
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.PuncturedSurface -/
section
open Set Topology
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
def foldDiskToHalfDisk :
    ChartKind.disk.modelRegion → ChartKind.halfDisk.modelRegion :=
  fun p => ⟨(foldPlaneToHalfSpace p).1, by
    constructor
    · have hp : (p : Plane) ∈ Metric.ball 0 1 := by
        exact p.2
      simpa only [Metric.mem_ball, dist_zero_right, norm_foldPlaneToHalfSpace] using hp
    · exact (foldPlaneToHalfSpace p).2⟩
theorem continuous_foldDiskToHalfDisk : Continuous foldDiskToHalfDisk := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp
    (continuous_foldPlaneToHalfSpace.comp continuous_subtype_val)
theorem finite_preimage_foldDiskToHalfDisk
    (s : Set ChartKind.halfDisk.modelRegion) (hs : s.Finite) :
    (foldDiskToHalfDisk ⁻¹' s).Finite := by
  apply hs.preimage'
  intro q hq
  let candidates : Set Plane := {q.1, reflectAcrossHalfPlaneBoundary q.1}
  have hcandidates : candidates.Finite := by
    exact (Set.finite_singleton _).insert _
  have hpreCandidates :
      ((Subtype.val : ChartKind.disk.modelRegion → Plane) ⁻¹' candidates).Finite :=
    Set.Finite.preimage Subtype.val_injective.injOn hcandidates
  apply hpreCandidates.subset
  intro p hp
  change foldDiskToHalfDisk p = q at hp
  have hval : (foldPlaneToHalfSpace (p : Plane)).1 = (q : Plane) :=
    congrArg Subtype.val hp
  have h0 : |(p : Plane) 0| = (q : Plane) 0 := by
    simpa [foldPlaneToHalfSpace] using congrArg (fun z : Plane => z 0) hval
  have h1 : (p : Plane) 1 = (q : Plane) 1 := by
    simpa [foldPlaneToHalfSpace] using congrArg (fun z : Plane => z 1) hval
  have hq0 : 0 ≤ (q : Plane) 0 := q.2.2
  rcases (abs_eq hq0).mp h0 with hpos | hneg
  · change (p : Plane) ∈ candidates
    exact Set.mem_insert_iff.mpr (Or.inl (plane_ext hpos h1))
  · change (p : Plane) ∈ candidates
    apply Set.mem_insert_iff.mpr
    right
    apply Set.mem_singleton_iff.mpr
    apply plane_ext
    · simpa [reflectAcrossHalfPlaneBoundary] using hneg
    · simpa [reflectAcrossHalfPlaneBoundary] using h1
theorem surjective_foldDiskToHalfDisk :
    Function.Surjective foldDiskToHalfDisk := by
  intro q
  let p : ChartKind.disk.modelRegion := ⟨q.1, by
    simpa [ChartKind.modelRegion] using q.2.1⟩
  refine ⟨p, Subtype.ext ?_⟩
  apply plane_ext
  · simp [foldDiskToHalfDisk, foldPlaneToHalfSpace, abs_of_nonneg q.2.2, p]
  · simp [foldDiskToHalfDisk, foldPlaneToHalfSpace, p]
theorem diskModel_compl_finite_isPathConnected
    (s : Set ChartKind.disk.modelRegion) (hs : s.Finite) :
    IsPathConnected sᶜ := by
  let e : Plane ≃ₜ ChartKind.disk.modelRegion := Homeomorph.unitBall
  rw [← e.isPathConnected_preimage]
  rw [preimage_compl]
  apply Set.Countable.isPathConnected_compl_of_one_lt_rank
  · apply Module.one_lt_rank_of_one_lt_finrank
    simp [Plane]
  · exact (Set.Finite.preimage e.injective.injOn hs).countable
theorem halfDiskModel_compl_finite_isPathConnected
    (s : Set ChartKind.halfDisk.modelRegion) (hs : s.Finite) :
    IsPathConnected sᶜ := by
  have hpre : (foldDiskToHalfDisk ⁻¹' s).Finite :=
    finite_preimage_foldDiskToHalfDisk s hs
  have hpath :
      IsPathConnected ((foldDiskToHalfDisk ⁻¹' s)ᶜ) :=
    diskModel_compl_finite_isPathConnected _ hpre
  have himage := hpath.image continuous_foldDiskToHalfDisk
  rw [← preimage_compl,
    Set.image_preimage_eq _ surjective_foldDiskToHalfDisk] at himage
  exact himage
theorem ChartKind.isPathConnected_compl_finite
    (k : ChartKind) (s : Set k.modelRegion) (hs : s.Finite) :
    IsPathConnected sᶜ := by
  cases k with
  | disk => exact diskModel_compl_finite_isPathConnected s hs
  | halfDisk => exact halfDiskModel_compl_finite_isPathConnected s hs
namespace MoiseChart
variable {S : Type*} [TopologicalSpace S] (c : MoiseChart S)
theorem isPathConnected_compl_finite_subtype
    (s : Set c.domain) (hs : s.Finite) :
    IsPathConnected sᶜ := by
  let t : Set c.kind.modelRegion := c.chart.symm ⁻¹' s
  have ht : t.Finite :=
    Set.Finite.preimage c.chart.symm.injective.injOn hs
  have hmodel : IsPathConnected tᶜ :=
    c.kind.isPathConnected_compl_finite t ht
  have hpre : IsPathConnected (c.chart ⁻¹' tᶜ) :=
    c.chart.isPathConnected_preimage.mpr hmodel
  have heq : c.chart ⁻¹' t = s := by
    ext x
    simp [t]
  rw [preimage_compl, heq] at hpre
  exact hpre
theorem isPathConnected_domain_diff_finite
    (s : Set S) (hs : s.Finite) :
    IsPathConnected (c.domain \ s) := by
  let t : Set c.domain := (Subtype.val : c.domain → S) ⁻¹' s
  have ht : t.Finite :=
    Set.Finite.preimage Subtype.val_injective.injOn hs
  have hpath : IsPathConnected tᶜ :=
    c.isPathConnected_compl_finite_subtype t ht
  have himage := hpath.image continuous_subtype_val
  convert himage using 1
  ext x
  simp [t]
end MoiseChart
theorem isConnected_compl_finite_of_locally_pathConnected
    {S : Type*} [TopologicalSpace S] [T1Space S] [ConnectedSpace S]
    {F : Set S} (hF : F.Finite)
    (hlocal : ∀ p ∈ F, ∃ U : Set S,
      IsOpen U ∧ p ∈ U ∧ IsPathConnected (U \ F)) :
    IsConnected Fᶜ := by
  classical
  by_cases hFempty : F = ∅
  · simpa [hFempty] using
      (isConnected_univ : IsConnected (Set.univ : Set S))
  have hcomplNonempty : Fᶜ.Nonempty := by
    obtain ⟨p, hpF⟩ := Set.nonempty_iff_ne_empty.mpr hFempty
    obtain ⟨U, _hUopen, _hpU, hpath⟩ := hlocal p hpF
    obtain ⟨x, _hxU, hxF⟩ := hpath.nonempty
    exact ⟨x, hxF⟩
  refine ⟨hcomplNonempty, ?_⟩
  intro u v hu hv hcover hUne hVne
  by_contra hinter
  let A : Set S := Fᶜ ∩ u
  let B : Set S := Fᶜ ∩ v
  have hAopen : IsOpen A := hF.isClosed.isOpen_compl.inter hu
  have hBopen : IsOpen B := hF.isClosed.isOpen_compl.inter hv
  have hABcover : Fᶜ ⊆ A ∪ B := by
    intro x hx
    rcases hcover hx with hxu | hxv
    · exact Or.inl ⟨hx, hxu⟩
    · exact Or.inr ⟨hx, hxv⟩
  have hABdisjoint : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    exact hinter ⟨x, hxA.1, hxA.2, hxB.2⟩
  choose U hUopen hpU hUpath using
    fun p : F ↦ hlocal p.1 p.2
  have hside (p : F) :
      U p \ F ⊆ A ∨ U p \ F ⊆ B := by
    obtain ⟨x, hx⟩ := (hUpath p).nonempty
    rcases hABcover hx.2 with hxA | hxB
    · left
      exact (hUpath p).isConnected.isPreconnected.subset_left_of_subset_union
        hAopen hBopen hABdisjoint
        (fun _ hy ↦ hABcover hy.2) ⟨x, hx, hxA⟩
    · right
      exact (hUpath p).isConnected.isPreconnected.subset_right_of_subset_union
        hAopen hBopen hABdisjoint
        (fun _ hy ↦ hABcover hy.2) ⟨x, hx, hxB⟩
  let Left (p : F) : Prop := U p \ F ⊆ A
  have hright (p : F) (hp : ¬Left p) :
      U p \ F ⊆ B :=
    (hside p).resolve_left hp
  let W (p : F) : Set S := U p \ (F \ {p.1})
  have hWopen (p : F) : IsOpen (W p) := by
    exact (hUopen p).inter (hF.sdiff |>.isClosed.isOpen_compl)
  have hpW (p : F) : p.1 ∈ W p := by
    refine ⟨hpU p, ?_⟩
    rintro ⟨_, hpne⟩
    exact hpne rfl
  have eq_center_of_mem_W_of_mem_F (p : F) {x : S}
      (hxW : x ∈ W p) (hxF : x ∈ F) :
      x = p.1 := by
    by_contra hxp
    apply hxW.2
    exact ⟨hxF, by simpa using hxp⟩
  let L : Set S := {x | ∃ p : F, Left p ∧ x = p.1}
  let R : Set S := {x | ∃ p : F, ¬Left p ∧ x = p.1}
  let A' : Set S := A ∪ L
  let B' : Set S := B ∪ R
  have hA'open : IsOpen A' := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    rcases hx with hxA | ⟨p, hpLeft, rfl⟩
    · exact ⟨A, Set.subset_union_left, hAopen, hxA⟩
    · refine ⟨W p, ?_, hWopen p, hpW p⟩
      intro y hyW
      by_cases hyF : y ∈ F
      · right
        exact ⟨p, hpLeft, eq_center_of_mem_W_of_mem_F p hyW hyF⟩
      · left
        exact hpLeft ⟨hyW.1, hyF⟩
  have hB'open : IsOpen B' := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    rcases hx with hxB | ⟨p, hpLeft, rfl⟩
    · exact ⟨B, Set.subset_union_left, hBopen, hxB⟩
    · refine ⟨W p, ?_, hWopen p, hpW p⟩
      intro y hyW
      by_cases hyF : y ∈ F
      · right
        exact ⟨p, hpLeft, eq_center_of_mem_W_of_mem_F p hyW hyF⟩
      · left
        exact hright p hpLeft ⟨hyW.1, hyF⟩
  have hA'B'disjoint : Disjoint A' B' := by
    rw [Set.disjoint_left]
    intro x hxA' hxB'
    rcases hxA' with hxA | ⟨p, hpLeft, hp⟩
    · rcases hxB' with hxB | ⟨q, _hqLeft, hq⟩
      · exact Set.disjoint_left.mp hABdisjoint hxA hxB
      · exact hxA.1 (hq ▸ q.2)
    · rcases hxB' with hxB | ⟨q, hqLeft, hq⟩
      · exact hxB.1 (hp ▸ p.2)
      · apply hqLeft
        have hpq : p = q := by
          apply Subtype.ext
          exact hp.symm.trans hq
        simpa [hpq] using hpLeft
  have hA'B'cover : (Set.univ : Set S) ⊆ A' ∪ B' := by
    intro x _
    by_cases hxF : x ∈ F
    · let p : F := ⟨x, hxF⟩
      by_cases hpLeft : Left p
      · exact Or.inl (Or.inr ⟨p, hpLeft, rfl⟩)
      · exact Or.inr (Or.inr ⟨p, hpLeft, rfl⟩)
    · rcases hABcover hxF with hxA | hxB
      · exact Or.inl (Or.inl hxA)
      · exact Or.inr (Or.inl hxB)
  have hA'ne : ((Set.univ : Set S) ∩ A').Nonempty := by
    obtain ⟨x, hxF, hxu⟩ := hUne
    exact ⟨x, Set.mem_univ x, Or.inl ⟨hxF, hxu⟩⟩
  have hB'ne : ((Set.univ : Set S) ∩ B').Nonempty := by
    obtain ⟨x, hxF, hxv⟩ := hVne
    exact ⟨x, Set.mem_univ x, Or.inl ⟨hxF, hxv⟩⟩
  obtain ⟨x, _, hxA', hxB'⟩ := isPreconnected_univ
    A' B' hA'open hB'open hA'B'cover hA'ne hB'ne
  exact Set.disjoint_left.mp hA'B'disjoint hxA' hxB'
theorem isConnected_compl_finite_surface
    {S : Type*} [TopologicalSpace S] [T1Space S] [ConnectedSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S]
    {F : Set S} (hF : F.Finite) :
    IsConnected Fᶜ := by
  apply isConnected_compl_finite_of_locally_pathConnected hF
  intro p hpF
  obtain ⟨c, _hfaithful, hcore⟩ :=
    exists_moiseChart_core_mem_nhds S p
  refine ⟨c.domain, c.isOpen_domain, ?_,
    c.isPathConnected_domain_diff_finite F hF⟩
  exact c.core_subset_domain (mem_of_mem_nhds hcore)
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.DualConnectivity -/
section
open scoped Manifold
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace TriangleFamily
variable {Vertex : Type*} [DecidableEq Vertex]
def FaceReachable (faces : Finset (Finset Vertex)) (root : Face faces)
    (t : Finset Vertex) : Prop :=
  ∃ ht : t ∈ faces,
    Relation.ReflTransGen (FaceAdjacent faces) root ⟨t, ht⟩
omit [DecidableEq Vertex] in
theorem faceReachable_iff
    {faces : Finset (Finset Vertex)} (root f : Face faces) :
    FaceReachable faces root f.1 ↔
      Relation.ReflTransGen (FaceAdjacent faces) root f := by
  constructor
  · rintro ⟨hf, hpath⟩
    simpa only [Subtype.coe_eta] using hpath
  · intro hpath
    exact ⟨f.2, hpath⟩
omit [DecidableEq Vertex] in
theorem faceReachable_root
    {faces : Finset (Finset Vertex)} (root : Face faces) :
    FaceReachable faces root root.1 :=
  (faceReachable_iff root root).2 Relation.ReflTransGen.refl
omit [DecidableEq Vertex] in
theorem not_faceAdjacent_of_faceReachable_of_not
    {faces : Finset (Finset Vertex)} (root f g : Face faces)
    (hf : FaceReachable faces root f.1)
    (hg : ¬FaceReachable faces root g.1) :
    ¬FaceAdjacent faces f g := by
  intro hfg
  apply hg
  have hpath : Relation.ReflTransGen (FaceAdjacent faces) root f :=
    (faceReachable_iff root f).1 hf
  have hpath' : Relation.ReflTransGen (FaceAdjacent faces) root g :=
    Relation.ReflTransGen.tail hpath hfg
  exact (faceReachable_iff root g).2 hpath'
end TriangleFamily
namespace Moise
namespace PartialTriangulation
variable {S : Type*} [TopologicalSpace S] (T : PartialTriangulation S)
theorem isDualConnected_of_support_eq_univ
    [T2Space S] [ConnectedSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S]
    (hcovers : T.support = Set.univ) :
    TriangleFamily.IsDualConnected T.faces := by
  classical
  by_contra hnotDual
  simp only [TriangleFamily.IsDualConnected, not_forall] at hnotDual
  obtain ⟨root, other, hother⟩ := hnotDual
  let Reach : Finset T.Vertex → Prop :=
    TriangleFamily.FaceReachable T.faces root
  let A : Set S := (T.restrictFaces Reach).support
  let B : Set S := (T.restrictFaces fun t ↦ ¬Reach t).support
  let vertices : Set S :=
    Set.range fun v : T.toIntrinsic.UsedVertex ↦
      T.embed (T.toIntrinsic.vertexPoint v)
  have hAclosed : IsClosed A :=
    (T.restrictFaces Reach).isCompact_support.isClosed
  have hBclosed : IsClosed B :=
    (T.restrictFaces fun t ↦ ¬Reach t).isCompact_support.isClosed
  have hverticesFinite : vertices.Finite :=
    Set.finite_range _
  have hABcover : (Set.univ : Set S) ⊆ A ∪ B := by
    intro x _
    have hxSupport : x ∈ T.support := by
      rw [hcovers]
      exact Set.mem_univ x
    obtain ⟨z, rfl⟩ := hxSupport
    rcases z.2.2 with ⟨t, ht, hzt⟩
    by_cases hReach : Reach t
    · left
      change T.embed z ∈ (T.restrictFaces Reach).support
      rw [T.restrictFaces_support]
      exact ⟨z, ⟨t, ht, hReach, hzt⟩, rfl⟩
    · right
      change T.embed z ∈ (T.restrictFaces fun t ↦ ¬Reach t).support
      rw [T.restrictFaces_support]
      exact ⟨z, ⟨t, ht, hReach, hzt⟩, rfl⟩
  have hABinter : A ∩ B ⊆ vertices := by
    rintro x ⟨hxA, hxB⟩
    change x ∈ (T.restrictFaces Reach).support at hxA
    rw [T.restrictFaces_support] at hxA
    change x ∈ (T.restrictFaces fun t ↦ ¬Reach t).support at hxB
    rw [T.restrictFaces_support] at hxB
    rcases hxA with ⟨a, ⟨f, hf, hfReach, haf⟩, hax⟩
    rcases hxB with ⟨b, ⟨g, hg, hgNotReach, hbg⟩, hbx⟩
    have hab : a = b :=
      T.isEmbedding.injective (hax.trans hbx.symm)
    subst b
    let fFace : TriangleFamily.Face T.faces := ⟨f, hf⟩
    let gFace : TriangleFamily.Face T.faces := ⟨g, hg⟩
    have hnotAdjacent :
        ¬TriangleFamily.FaceAdjacent T.faces fFace gFace :=
      TriangleFamily.not_faceAdjacent_of_faceReachable_of_not
        root fFace gFace hfReach hgNotReach
    have hcard : (f ∩ g).card ≤ 1 := by
      simpa [fFace, gFace] using
        TriangleFamily.card_inter_le_one_of_not_faceAdjacent hnotAdjacent
    have haInter :
        a ∈ T.toIntrinsic.faceCarrier (f ∩ g) := by
      rw [← T.toIntrinsic.faceCarrier_inter f g]
      exact ⟨haf, hbg⟩
    obtain ⟨v, hav⟩ :=
      T.toIntrinsic.exists_eq_vertexPoint_of_mem_faceCarrier_of_card_le_one
        (⟨f, hf⟩ : T.toIntrinsic.Face)
        Finset.inter_subset_left hcard haInter
    refine ⟨v, ?_⟩
    exact (congrArg T.embed hav.symm).trans hax
  have hotherNotReach : ¬Reach other.1 := by
    intro hReach
    apply hother
    exact (TriangleFamily.faceReachable_iff root other).1 hReach
  let rootCenter : S :=
    T.embed (T.toIntrinsic.faceCenter
      (⟨root.1, root.2⟩ : T.toIntrinsic.Face))
  let otherCenter : S :=
    T.embed (T.toIntrinsic.faceCenter
      (⟨other.1, other.2⟩ : T.toIntrinsic.Face))
  have hrootCenterA : rootCenter ∈ A := by
    change rootCenter ∈ (T.restrictFaces Reach).support
    rw [T.restrictFaces_support]
    refine ⟨T.toIntrinsic.faceCenter
      (⟨root.1, root.2⟩ : T.toIntrinsic.Face), ?_, rfl⟩
    refine ⟨root.1, root.2, ?_,
      T.toIntrinsic.faceCenter_mem_faceCarrier
        (⟨root.1, root.2⟩ : T.toIntrinsic.Face)⟩
    exact TriangleFamily.faceReachable_root root
  have hotherCenterB : otherCenter ∈ B := by
    change otherCenter ∈ (T.restrictFaces fun t ↦ ¬Reach t).support
    rw [T.restrictFaces_support]
    refine ⟨T.toIntrinsic.faceCenter
      (⟨other.1, other.2⟩ : T.toIntrinsic.Face), ?_, rfl⟩
    exact ⟨other.1, other.2, hotherNotReach,
      T.toIntrinsic.faceCenter_mem_faceCarrier
        (⟨other.1, other.2⟩ : T.toIntrinsic.Face)⟩
  have hrootCenterNotVertices : rootCenter ∈ verticesᶜ := by
    rintro ⟨v, hv⟩
    apply T.toIntrinsic.faceCenter_ne_vertexPoint
      (⟨root.1, root.2⟩ : T.toIntrinsic.Face) v
    apply T.isEmbedding.injective
    simpa [rootCenter] using hv.symm
  have hotherCenterNotVertices : otherCenter ∈ verticesᶜ := by
    rintro ⟨v, hv⟩
    apply T.toIntrinsic.faceCenter_ne_vertexPoint
      (⟨other.1, other.2⟩ : T.toIntrinsic.Face) v
    apply T.isEmbedding.injective
    simpa [otherCenter] using hv.symm
  have hrootCenterNotB : rootCenter ∈ Bᶜ := by
    intro hrootB
    exact hrootCenterNotVertices (hABinter ⟨hrootCenterA, hrootB⟩)
  have hotherCenterNotA : otherCenter ∈ Aᶜ := by
    intro hotherA
    exact hotherCenterNotVertices (hABinter ⟨hotherA, hotherCenterB⟩)
  have hcover : verticesᶜ ⊆ Bᶜ ∪ Aᶜ := by
    intro x hxVertices
    by_cases hxA : x ∈ A
    · left
      intro hxB
      exact hxVertices (hABinter ⟨hxA, hxB⟩)
    · exact Or.inr hxA
  have hleftNonempty : (verticesᶜ ∩ Bᶜ).Nonempty :=
    ⟨rootCenter, hrootCenterNotVertices, hrootCenterNotB⟩
  have hrightNonempty : (verticesᶜ ∩ Aᶜ).Nonempty :=
    ⟨otherCenter, hotherCenterNotVertices, hotherCenterNotA⟩
  obtain ⟨x, _hxVertices, hxNotB, hxNotA⟩ :=
    (isConnected_compl_finite_surface hverticesFinite).isPreconnected
      Bᶜ Aᶜ hBclosed.isOpen_compl hAclosed.isOpen_compl
      hcover hleftNonempty hrightNonempty
  rcases hABcover (Set.mem_univ x) with hxA | hxB
  · exact hxNotA hxA
  · exact hxNotB hxB
end PartialTriangulation
end Moise
namespace GeometricTriangulation
variable {S : Type*} [TopologicalSpace S] (T : GeometricTriangulation S)
theorem faces_isDualConnected
    [ConnectedSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] :
    TriangleFamily.IsDualConnected T.faces := by
  letI : T2Space S := T.t2Space
  let P : Moise.PartialTriangulation S := {
    Vertex := T.Vertex
    faces := T.faces
    faces_card := T.faces_card
    embed := T.homeo
    isEmbedding := T.homeo.isEmbedding }
  have hsupport : P.support = Set.univ :=
    Set.range_eq_univ.mpr T.homeo.surjective
  exact P.isDualConnected_of_support_eq_univ hsupport
end GeometricTriangulation
end ClassificationOfSurfaces
end Topology
end LeanEval
end

open LeanEval.Topology.ClassificationOfSurfaces

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1.H1 := by
  intro M _ _ _ _ _ _ V _ _ F cards ⟨homeo⟩
  let T : GeometricTriangulation M := { Vertex := V, faces := F, faces_card := cards, homeo := homeo }
  exact T.faces_isDualConnected
