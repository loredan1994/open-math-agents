import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1
import Mathlib
/-!
# Finite regular chart cores on a compact surface

The local chart constructions, no-retraction proof and invariance of domain proofs are adapted from mccorvie/classification-of-surfaces, revision e3c7230fe78d7b056a415d9ecae6f77887046b32. Copyright 2026 ClassificationOfSurfaces contributors. The invariance of domain argument is due to Steven Sivek and Kai Lam. Copyright 2025 Steven Sivek and 2026 Kai Lam. All reused work is licensed under the Apache License, Version 2.0.
-/

section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise

/-- The Euclidean plane used throughout the Moise route. -/
abbrev Plane : Type :=
  EuclideanSpace ℝ (Fin 2)


end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval

end

section
open scoped Manifold

namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces

/-- Topological invariance of the boundary stratum for C0 half-space charts: a mathlib
manifold-boundary point is sent by every preferred half-space chart containing it to the frontier
of that chart's extended target.

The unconditional C0 instance is proved in `Moise/BoundaryInvariant.lean`; the interface remains
here so low-level surface declarations do not import the invariance-of-domain development. -/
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


end ClassificationOfSurfaces
end Topology
end LeanEval

end

section
namespace LeanEval.Topology.ClassificationOfSurfaces.InvarianceOfDomain

open MeasureTheory Metric Set ContinuousLinearMap LinearMap Topology Polynomial

variable {E} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (E) in
/-- `BrouwerFixedPoint E` is a typeclass asserting that the Brouwer fixed point theorem holds for
  the closed unit ball in the inner product space `E`.  That is: for every continuous map
  `f : closedBall 0 1 → closedBall 0 1`, there exists `x` such that `f x = x`.
  This is assumed and used to prove invariance of domain. -/
class BrouwerFixedPoint : Prop where
  brouwer_fixed_point (f : (closedBall (0 : E) 1) → (closedBall 0 1))
    (hf : Continuous f) : ∃ x, f x = x

/-- On a compact set, any continuous map can be uniformly approximated by a differentiable map. -/
theorem differentiable_approx_of_continuous {δ : ℝ} (hδ : 0 < δ) {U : Set E}
    (hUcompact : IsCompact U) (G : E → E) (hG_cont : Continuous G) [Nontrivial E] :
    ∃ (P : C(E, E)), Differentiable ℝ P ∧ ∀ y ∈ U, ‖P y - G y‖ < δ := by
  let basis := stdOrthonormalBasis ℝ E
  let n := Module.finrank ℝ E
  -- We construct the subalgebra of polynomials from `ℝ^n` to `ℝ` and show they are differentiable
  -- Projecting onto one of the axes is continuous and differentiable
  let coord (i : Fin n) : C(E, ℝ) :=
    { toFun := fun x => basis.toBasis.equivFunL x i
      continuous_toFun := by fun_prop}
  have hcoord_diff (i : Fin n) : Differentiable ℝ (coord i) :=
    ((ContinuousLinearMap.proj i).comp
    (basis.toBasis.equivFunL : E →L[ℝ] (Fin n → ℝ))).differentiable
  -- This gives us the subalgebra of polynomials.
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
  -- This subalgebra of polynomials separates points.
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
  -- Define `C` as the operator norm for l.symm
  let C := ‖(coordEquiv.symm : (Fin n → ℝ) →L[ℝ] E)‖
  let ε' := δ / (2 * C)
  have hε' : 0 < ε' := div_pos (hδ) (mul_pos zero_lt_two hpos_symm)
  -- Using the Stone-Weierstrass theorem, pick each `P_i` to be `ε'-close` to each `G_i`.
  have approx (i : Fin n) :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    hAsep (G_i i) hUcompact hε'
  choose p_i hp_i using approx
  -- Construct `P` as a function from `ℝ^n` to `ℝ^n` using the component functions `P_i`.
  let P : C(E, E) :=
    { toFun := fun y => basis.toBasis.equivFunL.symm (fun i => (p_i i : C(E, ℝ)) y),
      continuous_toFun := by fun_prop}
  -- The difference between `P` and `G` on `Σ` is bounded by `δ`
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
/-- Stability of zero (Lemma 6). If `G` is a left inverse of `f` on the closed ball,
    and `Gtilde` is a continuous function on `f(Bⁿ)` with `‖G - Gtilde‖ ≤ 1` pointwise,
    then `Gtilde` has a zero in `f(Bⁿ)`. -/
lemma stability_of_zero (f : E → E) (hf_cont : ContinuousOn f (closedBall 0 1))
    (G : C(E, E)) (hG_left_inv : ∀ x ∈ closedBall 0 1, G (f x) = x)
    (Gtilde : E → E) (hGtilde_cont : ContinuousOn Gtilde (f '' closedBall 0 1))
    (hbound : ∀ y ∈ f '' closedBall 0 1, ‖G y - Gtilde y‖ ≤ 1) :
    ∃ y ∈ f '' closedBall 0 1, Gtilde y = 0 := by
  -- Define the function whose fixed point gives the zero of `Gtilde`
  let diff_fun : E → E := fun x => x - Gtilde (f x)
  -- `B^n` contains the image of itself under diff_fun.
  have hMapsTo : Set.MapsTo diff_fun (closedBall 0 1) (closedBall 0 1) :=
    fun x hx => by grind [mem_closedBall_zero_iff]
  -- `diff_fun` is continuous on `B^n`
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

/-- Let `B^n` be the closed unit ball (closedBall 0 1).
Let `f : B^n → ℝ^n` be an continuous injective map.
Then `f(0)` lies in the interior of `f(B^n)`. -/
theorem invariance_of_domain_interior (f : E → E)
    (hf_cont : ContinuousOn f (closedBall 0 1)) (hf_inj : Set.InjOn f (closedBall 0 1))
    : f 0 ∈ interior (f ''(closedBall 0 1)) := by
  -- In the case where `n = 0`, `ℝ^0` has only a single point.
  cases subsingleton_or_nontrivial E
  · have himage : f '' closedBall 0 1 = Set.univ := by
      ext y
      simp only [Set.mem_image, Set.mem_univ, iff_true]
      exact ⟨0, by simp, Subsingleton.elim _ _⟩
    rw [himage, interior_univ]; exact Set.mem_univ _
  -- The equivalence between `B^n` and `f(B^n)`.
  let FEquiv := Equiv.Set.imageOfInjOn f (closedBall 0 1) hf_inj
  -- The inverse map of `f` is continuous.
  let FInvCmap : C(f '' closedBall 0 1, (closedBall (0 : E) 1)) :=
  ⟨FEquiv.symm,  Continuous.continuous_symm_of_equiv_compact_to_t2 (continuous_induced_rng.mpr <|
    ContinuousOn.restrict hf_cont)⟩
  -- `f(B^n)` is closed.
  have hballimageclosed : IsClosed (f '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn hf_cont).isClosed
  -- The Tietze extension theorem, finding a continuous function `G` that extends `f⁻¹`.
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hballimageclosed FInvCmap
  -- `G` has a zero at `f 0`.
  have hG0 : G (f 0) = (0 : E) := by
    let fzero' : (f '' closedBall 0 1) := ⟨f 0, ⟨0, by simp, rfl⟩⟩
    have := congr($hG fzero')
    conv_lhs at this => simp [fzero']
    have H : (⟨f 0, ⟨0, by simp, rfl⟩⟩ : f '' closedBall 0 1) = FEquiv ⟨0, by simp⟩ :=
      Subtype.ext rfl
    simp [this, FInvCmap, fzero', H]
  let G' : C(E, E) := ⟨fun x => (G x : E), continuous_subtype_val.comp (ContinuousMap.continuous G)⟩
  -- Prove that `G` restricted to the image equals `FInvCmap`
  have hG_eq : ∀ y (hy : y ∈ f '' closedBall 0 1), G y = FInvCmap ⟨y, hy⟩ := by
    grind [ContinuousMap.restrict_apply]
  -- Now prove the left‑inverse property for `G'`
  have hG'_left_inv : ∀ x ∈ closedBall 0 1, G' (f x) = x := fun x hx =>
    (congr_arg Subtype.val (hG_eq (f x) (mem_image_of_mem f hx))).trans
    (congr_arg Subtype.val (FEquiv.symm_apply_apply ⟨x, hx⟩))
  -- Let `Gtilde : f(B^n) → ℝ^n` be a continuous function such that
  -- `‖G(y) - Gtilde(y)‖ ≤ 1 ∀ y ∈ f(B^n)`. Then `∃ y ∈ f (B^n)` such that `Gtilde(y)=0`.
  have hStability_of_zero (Gtilde : E → E) (hGtilde : ContinuousOn Gtilde (f '' closedBall 0 1))
      (hy : ∀ y ∈ (f '' closedBall 0 1), ‖G y - Gtilde y‖ ≤ 1) :
      ∃ y ∈ f '' closedBall 0 1, Gtilde y = 0 :=
    stability_of_zero f hf_cont G' hG'_left_inv Gtilde hGtilde hy
  -- By way of contradiction, we assume that `f(0)` is not an interior point of `f(B^n)` .
  -- From this, we construct a `Gtilde` as in the above lemma to derive a contradiction.
  by_contra hnotinterior
  -- `G` is continuous at `f(0)`.
  have hG_cont_at_f0 : ContinuousAt (fun x => (G x : E)) (f 0) := Continuous.continuousAt
    (continuous_subtype_val.comp (ContinuousMap.continuous G))
  rw [continuousAt_iff] at hG_cont_at_f0
  -- `G` is continuous on the whole space, so by picking `ε > 0` small enough,
  -- we can ensure `‖G(y)‖ ≤ 0.1` whenever `y ∈ ℝ^n` and `‖y - f(0)‖ ≤ 2ε`.
  obtain ⟨twoε, h2εpos, h2ε1⟩ := hG_cont_at_f0 0.1 (by norm_num)
  let ε : ℝ := twoε /2
  have hε1 : ε > 0 := half_pos h2εpos
  have h2εeq : twoε = 2 * ε := by ring
  -- As `f(0)` is not an interior point of `f(B^n)`, there exists a point `c ∈ ℝ^n` with
  -- `‖c - f(0)‖ < ε` not in `f(B^n)`.
  obtain ⟨c, hc1, hc2⟩ : ∃ c, dist c (f 0) < ε ∧ c ∉ f '' closedBall 0 1 := by
    rw [mem_interior] at hnotinterior
    push Not at hnotinterior
    specialize hnotinterior (ball (f 0) ε)
    simp only [isOpen_ball, mem_ball, dist_self, forall_const, imp_not_comm] at hnotinterior
    have hnotball := hnotinterior hε1
    rw [Set.not_subset] at hnotball
    obtain ⟨c, hc⟩ := hnotball
    exact ⟨c, ⟨mem_ball.mp hc.1, (Set.mem_compl_iff (f '' closedBall 0 1) c).mp hc.2⟩⟩
  -- `‖G(y)‖ ≤ 0.1` whenever `‖y - c‖ ≤ ε`.
  have hG_small (y : E) (h : ‖y - c‖ ≤ ε) : ‖(G y : E)‖ ≤ 0.1 := by
    rw [dist_eq_norm] at hc1
    have hdist : ‖y - f 0‖ < 2 * ε := by
      have hineq := norm_add_le (y - c) (c - f 0)
      simp only [sub_add_sub_cancel] at hineq; linarith
    grind [dist_zero_right, dist_eq_norm]
  -- Let `Σ₁ := {y ∈ f(B^n): ‖y - c‖ ≥ ε}`.
  let sigma1 : Set (E) := {y ∈ f '' closedBall 0 1 | ‖y - c‖ ≥ ε}
  -- Let `Σ₂ := {y ∈ ℝ^n : ‖y - c‖ = ε}`.
  let sigma2 : Set (E) := sphere c ε
  -- Let `Σ := Σ₁ ∪ Σ₂`.
  let sigma := sigma1 ∪ sigma2
  -- By construction, `Σ` is compact.
  -- `Σ₁` is compact.
  have hsigma1compact : IsCompact sigma1 := by
    rw [isCompact_iff_isClosed_bounded]
    -- `Σ₁` is the complement of the open ball, so it is closed.
    have hcompl : {y | ‖y - c‖ ≥ ε }ᶜ = ball c ε := by
      ext y; simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le, mem_ball_iff_norm]
    have hopen : IsOpen {y | ‖y - c‖ ≥ ε }ᶜ := hcompl ▸ isOpen_ball
    -- `f(B^n)` is compact as it is the image of a compact set under a continuous function
    -- As compact sets are bounded and `Σ₁` is contained in this, `Σ₁` is bounded.
    have himgcompact := IsCompact.image_of_continuousOn (isCompact_closedBall 0 1) hf_cont
    exact ⟨(IsClosed.and hballimageclosed ({isOpen_compl := (hopen) })), Bornology.IsBounded.subset
    (IsCompact.isBounded himgcompact) (Set.sep_subset (f '' closedBall 0 1) fun x ↦ ‖x - c‖ ≥ ε)⟩
  -- It remains to be shown that `Σ₂` is compact, which follows from it being a sphere.
  have hsigmacompact : IsCompact sigma := IsCompact.union hsigma1compact (isCompact_sphere c ε)
  -- Let `Φ` be the function `Φ(y) := max(ε / ‖y - c‖, 1)) * (y - c)`.
  let Phi : (E) → (E) := fun y => c + (max (ε / ‖y - c‖) (1 : ℝ)) • (y - c)
  -- The image of `f(B^n)` under `Φ` is `Σ`.
  have hPhiimg (y : E) (hy : y ∈ f '' closedBall 0 1) : Phi y ∈ sigma := by
    simpa only [Phi, sigma, sigma1, sigma2] using
      radialProjection_mem_sep_union_sphere c hε1 hc2 hy
  -- `Φ` is continuous.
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
  -- By construction, `G` is non-zero on `Σ₁`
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
  -- The norm of `G` is continuous on `Σ₁`
  let normG : E → ℝ := fun y => ‖(G y : E)‖
  have hGconton : ContinuousOn G (f '' closedBall 0 1) := (ContinuousMap.continuous G).continuousOn
  have hgnormconton1 : ContinuousOn normG sigma1 :=
    ContinuousOn.norm (continuous_subtype_val.comp_continuousOn
    (ContinuousOn.mono hGconton (Set.sep_subset (f '' closedBall 0 1) fun x ↦ ‖x - c‖ ≥ ε)))
  -- As `Σ₁` is compact, `G` is bounded below on `Σ₁` by some `δ > 0`.
  -- We can shrink `δ` to assume `δ < 0.1`.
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
  -- It is possible that `P` vanishes on `Σ₂`, so we construct a perturbation `P'` that does not.
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  -- `Σ₂` has measure `0`; `P` is differentiable. The image of `Σ₂` under P also has measure `0`.
  have hP_image_null : volume (P '' (sphere c ε)) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    hP_diff.differentiableOn
    (MeasureTheory.Measure.addHaar_sphere_of_ne_zero volume c (ne_of_gt hε1))
  -- As the image of `Σ₂` under P also has measure `0`, we can find a point v in the ball of radius
  -- δ that is neither in `Σ₁` nor `Σ₂`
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
    -- Let `d` be a point of `Σ₁` such that `‖P(d)‖` takes its minimum value.
    let ⟨d, _, hd⟩ := IsCompact.exists_isMinOn hsigma1compact hsigma1nonempty hP_cont
    -- Let `k` be the minimum of these two, to ensure both properties.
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
  -- Let `P'` be the perturbation of `P` such that `P'(y) = P(y) - v`.
  let P' : C(E, E) := {toFun := fun y => P y - v, continuous_toFun:= by fun_prop}
  -- `v` is not in `Σ`.
  have hv_notin_sigma : v ∉ P '' sigma := by grind
  -- Define `Gtilde : f(B^n) → ℝ^n` as `Gtilde(y) = P'(Φ(y))`.
  let Gtilde : E → E := fun y => P' (Phi y)
  -- `Gtilde` is continuous.
  have hGtilde_cont : ContinuousOn Gtilde (f '' closedBall 0 1) :=
    (ContinuousMap.continuous P').comp_continuousOn hPhicont
  -- `P'` is never `0` on `Σ`. `Gtilde` is never `0`.
  have hGtilde_nonzero : ∀ y ∈ f '' closedBall 0 1, (P' ∘ Phi) y ≠ 0 :=
    fun y hy h_eq => (hv_notin_sigma) ⟨Phi y, hPhiimg y hy, sub_eq_zero.mp h_eq⟩
  -- We bound the difference between `G` and `Gtilde` by `1`.
  have hpeturb_bound : ∀ y ∈ f '' (closedBall (0 : E) 1), ‖G y - Gtilde y‖ ≤ 1 := by
    intro y hy
    -- There are two possible cases for the norm of `y - c`.
    by_cases hP : ε < ‖y - c‖
    · -- If `ε < ‖y - c‖`, then `Φ(y) = y`
      -- Thus `Gtilde(y) = G(Φ(y))`
      have hPhi : Phi y = y := by
        have hright : ε / ‖y - c‖ < 1 := by
          have hyc : 0 < ‖y - c‖ := by linarith
          rwa [div_lt_one hyc]
        simp [Phi, max_eq_right_of_lt hright]
      simp only [hPhi, Gtilde]
      -- We are using `P' = P - v`, `∀ y ∈ Σ, ‖P y - ↑(G y)‖ < δ` and `‖v‖ < δ`
      calc
        ‖G y - P' y‖ = ‖G y - (P y - v)‖ := rfl
        _ ≤ _ := by grw [sub_sub_eq_add_sub, add_sub_right_comm, norm_add_le, norm_sub_rev,
          hP_bound y (Or.inl ⟨hy, le_of_lt hP⟩), add_comm, hvnorm]
        _ ≤ _ := by linarith
    · -- If `‖y - c‖ ≤ ε`, then `Φ y ∈ Σ₂`.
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
  -- We derive a contradiction using the lemma for the stability of zero.
  obtain ⟨y, hy1, hy2⟩ := (((hStability_of_zero)) Gtilde hGtilde_cont) hpeturb_bound
  exact hGtilde_nonzero y hy1 hy2

/-- The invariance of domain theorem: if `U ⊆ E` is open,
  `f : E → E` is continuous on `U` and injective on `U`, then the image `f '' U` is open in `E`. -/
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
  -- Define `g` as a scaling and translating function.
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
  -- `e(0)` is in the interior using the prior version.
  have h_interior : e 0 ∈ interior (e '' closedBall 0 1) :=
    invariance_of_domain_interior e he_cont he_inj
  refine ⟨interior (f '' U), ⟨interior_subset, isOpen_interior, ?_⟩⟩
  unfold e g at h_interior
  rw [Set.image_comp, h_g_eq] at h_interior
  simp only [Function.comp_apply, smul_zero, zero_add] at h_interior
  grw [hfx, hclosedball] at h_interior
  exact h_interior

/-- If `f` is a partial equivalence continuous on its source, then it maps
    neighbourhoods of `x` (contained in the source) to neighbourhoods of `f(x)`. -/
theorem invariance_of_domain_partial_equiv {x : E} {s : Set E} {f : PartialEquiv E E}
    (hCont : ContinuousOn f f.source) : s ∈ nhds x → s ⊆ f.source →
    f '' s ∈ nhds (f x) := by
  intro hsin hsubset
  obtain ⟨a, ha1, ha2, ha3⟩ := _root_.mem_nhds_iff.mp hsin
  exact _root_.mem_nhds_iff.mpr ⟨f '' a, Set.image_mono ha1, invariance_of_domain_open_map (↑f) a
  ha2 (ContinuousOn.mono hCont (ha1.trans hsubset)) (Set.InjOn.mono (ha1.trans hsubset)
  (PartialEquiv.injOn f)), Set.mem_image_of_mem (↑f) ha3⟩

open Function ModelWithCorners TopologicalSpace

/-- A topological space has invariance of domain if each continuous partial equivalence maps
neighbourhoods contained in its source to neighbourhoods of the corresponding image point. -/
class HasInvarianceOfDomain (X : Type*) [TopologicalSpace X] : Prop where
  invariance_of_domain {x : X} {s : Set X} {f : PartialEquiv X X}
      (hCont : ContinuousOn f f.source) :
    s ∈ nhds x → s ⊆ f.source → f '' s ∈ nhds (f x)

/-- Apply a `HasInvarianceOfDomain` instance to a continuous partial equivalence. -/
theorem maps_nhds_to_nhds (X : Type*) [TopologicalSpace X]
    [instID : HasInvarianceOfDomain X] {x : X} {s : Set X} {f : PartialEquiv X X}
    (hCont : ContinuousOn f f.source) :
    s ∈ nhds x → s ⊆ f.source → f '' s ∈ nhds (f x) :=
  instID.invariance_of_domain hCont

/-- Brouwer's fixed-point theorem supplies invariance of domain in a finite-dimensional real
inner product space. -/
instance instHasInvarianceOfDomainOfBrouwerFixedPoint : HasInvarianceOfDomain E where
  invariance_of_domain := invariance_of_domain_partial_equiv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

omit [ChartedSpace H M] in
variable (I) (M) in
/-- If some `OpenPartialHomeomorph M H` sends a point to the interior of `range I`, then
so does any other `OpenPartialHomeomorph M H`. -/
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
/-- A point lies in the interior of M iff *any* `OpenPartialHomeomorph M H`
sends it to the interior of `range I`. -/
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
/-- A point lies on the boundary of M iff *any* `OpenPartialHomeomorph M H`
sends it to the frontier of `range I`. -/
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

section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise

open scoped Pointwise unitInterval

/-- The complex closed unit disk, used only as the standard model for the no-retraction
argument. -/
abbrev ClosedUnitDisk := Metric.closedBall (0 : ℂ) 1

/-- The boundary circle included in the closed unit disk. -/
def circleToClosedUnitDisk (z : Circle) : ClosedUnitDisk :=
  ⟨z, by
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Circle.norm_coe]⟩

@[simp] theorem circleToClosedUnitDisk_coe (z : Circle) :
    (circleToClosedUnitDisk z : ℂ) = z :=
  rfl

theorem continuous_circleToClosedUnitDisk : Continuous circleToClosedUnitDisk := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val

/-- The closed disk does not retract continuously onto its boundary circle. -/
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

/-- The Euclidean plane and the complex plane are linearly isometric, using the orthonormal
basis `(1, I)` of `ℂ` over `ℝ`. -/
noncomputable abbrev planeComplexIsometry : Plane ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- A complex unit direction, transported to the Euclidean plane, lies in the plane unit ball. -/
noncomputable def circleToPlaneClosedUnitBall (z : Circle) : Metric.closedBall (0 : Plane) 1 :=
  ⟨planeComplexIsometry.symm z, by
    rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map, Circle.norm_coe]⟩

/-- A point on the Euclidean unit sphere, transported to `ℂ`, is a point of `Circle`. -/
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

theorem continuous_circleToPlaneClosedUnitBall : Continuous circleToPlaneClosedUnitBall := by
  apply Continuous.subtype_mk
  exact planeComplexIsometry.symm.continuous.comp continuous_subtype_val

theorem continuous_planeUnitSphereToCircle : Continuous planeUnitSphereToCircle := by
  apply Continuous.subtype_mk
  exact planeComplexIsometry.continuous.comp continuous_subtype_val

/-- The linear isometry sends the complex unit disk to the plane unit ball. -/
noncomputable def complexDiskToPlaneClosedUnitBall
    (z : ClosedUnitDisk) : Metric.closedBall (0 : Plane) 1 :=
  ⟨planeComplexIsometry.symm z.1, by
    rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
    simpa [dist_zero_right] using Metric.mem_closedBall.mp z.2⟩

theorem continuous_complexDiskToPlaneClosedUnitBall :
    Continuous complexDiskToPlaneClosedUnitBall := by
  apply Continuous.subtype_mk
  exact planeComplexIsometry.symm.continuous.comp continuous_subtype_val

/-- The closed unit ball in the project's Euclidean plane does not retract onto its sphere. -/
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

section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise

open scoped InnerProductSpace

/-- The scale at which the ray from `p` through `x` meets the unit sphere.  Its intended use is
when `p` lies in the unit ball and `p ≠ x`. -/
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

/-- Brouwer's fixed-point theorem for the closed unit disk in the Euclidean plane. -/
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

section
open scoped Manifold

namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces

open InvarianceOfDomain Set

/-- C0 invariance of the boundary stratum for surface charts, derived from planar invariance of
domain. -/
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


end ClassificationOfSurfaces
end Topology
end LeanEval

end

section
open scoped Manifold
open Topology

namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise

open InvarianceOfDomain

/-- The closed right half-plane, the ambient model for `EuclideanHalfSpace 2`. -/
def HalfPlaneSet : Set Plane :=
  {v : Plane | 0 ≤ v 0}

theorem continuous_coordZero : Continuous fun v : Plane => v 0 :=
  PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) (0 : Fin 2)

theorem isOpen_posCoord : IsOpen {v : Plane | 0 < v 0} :=
  isOpen_lt continuous_const continuous_coordZero

section Recenter

/-- The recentering homeomorphism `v ↦ ε⁻¹ • (v - p)`, straightening the ball `ball p ε` onto
the unit ball. -/
noncomputable def recenter (p : Plane) (ε : ℝ) (hε : ε ≠ 0) : Plane ≃ₜ Plane :=
  (Homeomorph.addRight (-p)).trans (Homeomorph.smulOfNeZero ε⁻¹ (inv_ne_zero hε))

variable {p : Plane} {ε : ℝ}

theorem recenter_apply (hε : ε ≠ 0) (v : Plane) :
    recenter p ε hε v = ε⁻¹ • (v + -p) := rfl

theorem recenter_symm_apply (hε : ε ≠ 0) (w : Plane) :
    (recenter p ε hε).symm w = ε • w + p := by
  apply (recenter p ε hε).injective
  rw [Homeomorph.apply_symm_apply, recenter_apply]
  simp [add_assoc, smul_smul, inv_mul_cancel₀ hε]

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

/-- When the center sits on the edge line, recentering preserves the half-plane condition. -/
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

/-- A relatively open subset of the closed half-plane meets its own frontier only on the edge
line.  This is the geometric fact behind boundary-faithfulness of the extracted charts. -/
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

/- ## Moise charts -/

/-- The kind of a Moise chart: interior charts are disks, boundary charts are half-disks. -/
inductive ChartKind where
  | disk
  | halfDisk
deriving DecidableEq, Repr

/-- The model region of a chart kind: the open unit disk, or its closed-right half. -/
def ChartKind.modelRegion : ChartKind → Set Plane
  | .disk => Metric.ball 0 1
  | .halfDisk => {x ∈ Metric.ball 0 1 | 0 ≤ x 0}

/-- The model core of a chart kind: the closed disk of radius one half, or its right half.  Cores
are compact and their union over a chart cover is what the Radó induction absorbs. -/
def ChartKind.modelCore : ChartKind → Set Plane
  | .disk => Metric.closedBall 0 (1 / 2)
  | .halfDisk => {x ∈ Metric.closedBall 0 (1 / 2) | 0 ≤ x 0}

/-- A chart of the Moise cover: an open domain homeomorphic to the model disk or half-disk, with
the compact core marked out by the chart. -/
structure MoiseChart (S : Type*) [TopologicalSpace S] where
  /-- Whether this is an interior (disk) or boundary (half-disk) chart. -/
  kind : ChartKind
  /-- The chart domain. -/
  domain : Set S
  /-- Chart domains are open. -/
  isOpen_domain : IsOpen domain
  /-- The chart homeomorphism onto the model region. -/
  chart : domain ≃ₜ kind.modelRegion

namespace MoiseChart

variable {S : Type*} [TopologicalSpace S] (c : MoiseChart S)

/-- The core of a chart: the part of the domain corresponding to the model core. -/
def core : Set S :=
  Subtype.val '' (c.chart ⁻¹' {p : c.kind.modelRegion | (p : Plane) ∈ c.kind.modelCore})

theorem mem_core_iff {s : S} :
    s ∈ c.core ↔ ∃ hs : s ∈ c.domain, ((c.chart ⟨s, hs⟩ : Plane) ∈ c.kind.modelCore) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, by simpa using hy⟩
  · rintro ⟨hs, h⟩
    exact ⟨⟨s, hs⟩, h, rfl⟩

end MoiseChart

/- ## Extraction from the mathlib atlas -/

section Extraction

open scoped Manifold

variable (S : Type*) [TopologicalSpace S]
variable [ChartedSpace (EuclideanHalfSpace 2) S]

/-- A chart is boundary-faithful when its model kind honestly reflects the manifold boundary:
disk charts contain no manifold-boundary points, and in a half-disk chart the
manifold-boundary stratum is exactly the model edge line.

The forward half-disk implication is `ChartBoundaryInvariant`.  The reverse implication follows
from the same invariance-of-domain layer: chart independence identifies a zero normal coordinate
with the frontier of the half-space model. -/
def MoiseChart.BoundaryFaithful {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] (c : MoiseChart S) : Prop :=
  (c.kind = ChartKind.disk →
    ∀ y ∈ c.domain, y ∉ (modelWithCornersEuclideanHalfSpace 2).boundary S) ∧
  (c.kind = ChartKind.halfDisk →
    ∀ y (hy : y ∈ c.domain),
      y ∈ (modelWithCornersEuclideanHalfSpace 2).boundary S ↔
        ((c.chart ⟨y, hy⟩ : Plane) 0 = 0))

/-- The image of the preferred chart's target in the plane is a relatively open subset of the
closed half-plane. -/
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

/-- The chart image is an ambient plane neighborhood of the center's image when the latter is
away from the edge. -/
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

/-- The chart image is a relative half-plane neighborhood of the center's image. -/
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

/-- Boundary points of the chart source have edge-line chart coordinates: the chart-level
consequence of planar invariance of domain. -/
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

/-- Interior case of the chart extraction: a disk chart at a point whose preferred chart
coordinate is away from the edge. -/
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
  · -- disk charts contain no manifold-boundary points
    intro _ y hydom hybd
    have h0 := coordZero_of_boundary S x (hdom_sub hydom) hybd
    obtain ⟨-, hpos⟩ := hball hydom.2
    exact absurd h0 (ne_of_gt hpos)
  · -- vacuous: the kind is not halfDisk
    intro hk
    simp at hk
  · -- the core is a neighborhood of the center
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

/-- Boundary case of the chart extraction: a half-disk chart at a point whose preferred chart
coordinate lies on the edge line. -/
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
  · -- vacuous: the kind is not disk
    intro hk
    simp at hk
  · -- the manifold boundary is exactly the model edge line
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
  · -- the core is a neighborhood of the center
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

/-- **Local chart extraction** (Moise Ch. 8, Thm. 1, local part; bordered version).

Every point of an Eval surface has a boundary-faithful Moise chart whose core is a neighborhood
of the point: interior points get disk charts, edge points get half-disk charts, and invariance of
domain supplies boundary-faithfulness. -/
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
open LeanEval.Topology.ClassificationOfSurfaces.Moise Set Topology
theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1.H1 := by
  intro M _ _ _ _ _ _
  classical
  let D (b : Bool) : Set Plane := if b then {p ∈ Metric.ball (0 : Plane) 1 | 0 ≤ p 0} else Metric.ball (0 : Plane) 1
  let Good (K : Set M) := ∃ (b : Bool) (U : Set M) (_ : IsOpen U) (h : U ≃ₜ D b),
    (∀ y : U, y.1 ∈ (modelWithCornersEuclideanHalfSpace 2).boundary M ↔
      b = true ∧ (h y).1 0 = 0) ∧
    K = Subtype.val '' {y : U | (h y).1 ∈ Metric.closedBall 0 (1 / 2)}
  have hgood (c : MoiseChart M) (h : c.BoundaryFaithful) : Good c.core := by
    obtain ⟨kind, U, hU, chart⟩ := c
    cases kind with
    | disk =>
      refine ⟨false, U, hU, chart, ?_, rfl⟩
      intro y
      simpa using h.1 rfl y.1 y.2
    | halfDisk =>
      refine ⟨true, U, hU, chart, ?_, ?_⟩
      · intro y
        constructor
        · intro hy
          exact ⟨rfl, (h.2 rfl y.1 y.2).mp hy⟩
        · rintro ⟨_, hy⟩
          exact (h.2 rfl y.1 y.2).mpr hy
      · change Subtype.val '' {y : U | (chart y).1 ∈ Metric.closedBall 0 (1 / 2) ∧ 0 ≤ (chart y).1 0}
            = Subtype.val '' {y : U | (chart y).1 ∈ Metric.closedBall 0 (1 / 2)}
        congr 1
        ext y
        exact and_iff_left (chart y).2.2
  choose c faithful hcore using exists_moiseChart_core_mem_nhds M
  have hcover : (Set.univ : Set M) ⊆ ⋃ x : M, interior (c x).core := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hcore x)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => interior (c x).core) (fun _ => isOpen_interior) hcover
  refine ⟨t.image (fun x => (c x).core), ?_, ?_⟩
  · intro K hK
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hK
    exact hgood (c x) (faithful x)
  · apply Set.eq_univ_of_univ_subset
    intro x _
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    apply Set.mem_iUnion₂.mpr
    exact ⟨(c y).core, Finset.mem_image.mpr ⟨y, hy, rfl⟩, interior_subset hxy⟩
