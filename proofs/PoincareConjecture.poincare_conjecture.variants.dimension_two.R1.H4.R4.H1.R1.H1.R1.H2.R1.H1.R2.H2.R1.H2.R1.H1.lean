import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1
import Mathlib

/-! Finite triangle neighborhoods of compact sets in the disk and relative half disk.
The coordinate noncollinearity argument follows ClassificationOfSurfaces.Moise.Anchors
by the ClassificationOfSurfaces contributors (Apache-2.0). -/
open Set Topology Filter
namespace PlanarCompactPatch

abbrev E := EuclideanSpace ℝ (Fin 2)
def D (b : Bool) : Set E := if b then {p ∈ Metric.ball 0 1 | 0 ≤ p 0} else Metric.ball 0 1
def tri (a c s : ℝ) : Fin 3 → E := ![!₂[a,c], !₂[a+s,c], !₂[a,c+s]]

theorem independent (a c : ℝ) {s : ℝ} (hs : 0 < s) : AffineIndependent ℝ (tri a c s) := by
  apply affineIndependent_iff_not_collinear_set.mpr
  intro h
  obtain ⟨v,hv⟩ := (collinear_iff_of_mem (Set.mem_insert _ _)).mp h
  obtain ⟨r,hr⟩ := hv !₂[a+s,c] (by simp)
  obtain ⟨q,hq⟩ := hv !₂[a,c+s] (by simp)
  have h0 := congrArg (fun p : E => p 0) hr
  have h1 := congrArg (fun p : E => p 0) hq
  have h2 := congrArg (fun p : E => p 1) hq
  simp [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply] at h0 h1 h2
  rcases h1 with e | e
  · rw [e] at h2
    linarith
  · rw [e] at h0
    linarith

theorem belongs {a c s : ℝ} {z : E} (hs : 0 < s) (hx : a ≤ z 0) (hy : c ≤ z 1)
    (h : (z 0 - a) + (z 1 - c) ≤ s) : z ∈ convexHull ℝ (range (tri a c s)) := by
  let u := (z 0-a)/s
  let v := (z 1-c)/s
  have huv : u + v ≤ 1 := by
    dsimp [u,v]
    rw [←add_div,div_le_iff₀ hs]
    linarith
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx) hs.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hy) hs.le
  apply mem_convexHull_of_exists_fintype ![1-u-v,u,v] (tri a c s)
  · intro i
    fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_three] <;> ring
  · exact fun i => mem_range_self i
  · ext j
    fin_cases j <;> simp [tri,Fin.sum_univ_three,PiLp.add_apply,PiLp.smul_apply,u,v]
      <;> field_simp <;> ring

end PlanarCompactPatch

open Set Topology Filter
namespace PlanarCompactPatch

theorem localTriangle (b : Bool) (U : Set (D b)) (hU : IsOpen U) (x : D b) (hx : x ∈ U) :
    ∃ t : Fin 3 → E, AffineIndependent ℝ t ∧ convexHull ℝ (range t) ⊆ D b ∧
      x ∈ interior ((Subtype.val : D b → E) ⁻¹' convexHull ℝ (range t)) ∧
      ((Subtype.val : D b → E) ⁻¹' convexHull ℝ (range t)) ⊆ U := by
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
  have xb : (x : E) ∈ Metric.ball 0 1 := by cases b <;> first | exact x.2.1 | exact x.2
  have half (y : D b) (h : b = true) : 0 ≤ (y : E) 0 := by subst b; exact y.2.2
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (hV.inter Metric.isOpen_ball) x.1 ⟨hx,xb⟩
  let a (r : ℝ) := if b then max 0 (x.1 0-r) else x.1 0-r
  have a0 : a 0 = x.1 0 := by by_cases hb : b = true <;> simp [a,hb,half x]
  have ca : Continuous a := by by_cases hb : b = true <;> simp [a,hb] <;> fun_prop
  let t (r : ℝ) := tri (a r) (x.1 1-r) (4*r)
  have ct (i : Fin 3) : Continuous (fun r => t r i) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro j
    fin_cases i <;> fin_cases j <;> dsimp [tri,t] <;> fun_prop
  have t0 (i : Fin 3) : t 0 i = x.1 := by
    ext j
    fin_cases i <;> fin_cases j <;> simp [t,tri,a0]
  have ev (i : Fin 3) : ∀ᶠ r in 𝓝 (0 : ℝ), t r i ∈ Metric.ball x.1 ε :=
    (ct i).continuousAt.eventually_mem (by rw [t0]; exact Metric.ball_mem_nhds _ hε)
  obtain ⟨r,hr,ht⟩ := (Filter.eventually_all.mpr ev).exists_gt
  have s : 0 < 4*r := by positivity
  have ar : x.1 0-r ≤ a r := by by_cases hb : b = true <;> simp [a,hb]
  have a_le : a r ≤ x.1 0 := by by_cases hb : b = true <;> simp [a,hb,hr.le,half x]
  have ah (hb : b = true) : 0 ≤ a r := by simp [a,hb]
  let Q := convexHull ℝ (range (t r))
  have bound : Q ⊆ Metric.ball x.1 ε :=
    convexHull_min (Set.range_subset_iff.mpr ht) (convex_ball _ _)
  have coord : ∀ hb : b = true, Q ⊆ {p : E | 0 ≤ p 0} := by
    intro hb
    apply convexHull_min
    · rintro _ ⟨i,rfl⟩
      have ha := ah hb
      change 0 ≤ (t r i) 0
      fin_cases i <;> simp [t,tri] <;> linarith
    · intro x hx y hy u v hu hv huv
      change 0 ≤ u * x 0 + v * y 0
      exact add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)
  refine ⟨t r,independent _ _ s,?_,?_,fun y hy => (hball (bound hy)).1⟩
  · intro y hy
    have hy' := (hball (bound hy)).2
    by_cases hb : b = true
    · simpa [D,hb] using And.intro hy' (coord hb hy)
    · simpa [D,hb] using hy'
  · rw [mem_interior_iff_mem_nhds]
    have cj (i : Fin 2) : Continuous (fun z : D b => z.1 i) :=
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    have ex : ∀ᶠ z : D b in 𝓝 x, a r ≤ z.1 0 := by
      by_cases lt : a r < x.1 0
      · exact ((cj 0).continuousAt.eventually (lt_mem_nhds lt)).mono fun _ hz => hz.le
      · by_cases hb : b = true
        ·
          have zero : a r = 0 := by
            by_cases h : 0 ≤ x.1 0-r
            · exact False.elim (lt (by simp [a,hb,max_eq_right h,hr]))
            · simp [a,hb,max_eq_left (le_of_not_ge h)]
          exact Filter.Eventually.of_forall fun z => zero ▸ half z hb
        · exact False.elim (lt (by simp [a,hb,hr]))
    have ey : ∀ᶠ z : D b in 𝓝 x, x.1 1-r < z.1 1 :=
      (cj 1).continuousAt.eventually (lt_mem_nhds (by linarith))
    have es : ∀ᶠ z : D b in 𝓝 x, (z.1 0-a r)+(z.1 1-(x.1 1-r)) < 4*r :=
      (((cj 0).sub continuous_const).add ((cj 1).sub continuous_const)).continuousAt.eventually
        (gt_mem_nhds (by dsimp; linarith))
    filter_upwards [ex,ey,es] with z h0 h1 h2
    exact belongs s h0 h1.le h2.le

end PlanarCompactPatch

open Set Topology
namespace PlanarCompactPatch

theorem finite_patch (b : Bool) (K U : Set (D b)) (hc : IsCompact K) (ho : IsOpen U) (h : K ⊆ U) :
    ∃ S : Finset (Fin 3 → E), let J := ⋃ t ∈ S, convexHull ℝ (Set.range t)
      (∀ t ∈ S, AffineIndependent ℝ t) ∧ J ⊆ D b ∧
      K ⊆ interior ((Subtype.val : D b → E) ⁻¹' J) ∧ ((Subtype.val : D b → E) ⁻¹' J) ⊆ U := by
  classical
  choose t ind dom inside sub using fun p : K => localTriangle b U ho p.1 (h p.2)
  let N (p : K) := interior ((Subtype.val : D b → E) ⁻¹' convexHull ℝ (range (t p)))
  obtain ⟨I,cov⟩ := hc.elim_finite_subcover N (fun _ => isOpen_interior) (by
    intro p hp
    exact Set.mem_iUnion.mpr ⟨⟨p,hp⟩,inside ⟨p,hp⟩⟩)
  let S := I.image t
  let J := ⋃ v ∈ S, convexHull ℝ (range v)
  have incl {p : K} (hp : p ∈ I) : convexHull ℝ (range (t p)) ⊆ J := by
    intro y hy
    exact Set.mem_iUnion₂.mpr ⟨t p,Finset.mem_image_of_mem t hp,hy⟩
  refine ⟨S,?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hv
    exact ind p
  · intro y hy
    obtain ⟨v,hv,hy⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hv
    exact dom p hy
  · intro y hy
    obtain ⟨p,hp,hy⟩ := Set.mem_iUnion₂.mp (cov hy)
    exact interior_mono (Set.preimage_mono (incl hp)) hy
  · intro y hy
    obtain ⟨v,hv,hy⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hv
    exact sub p hy

end PlanarCompactPatch

theorem PlanarCompactPatch.desk :
  let E := EuclideanSpace ℝ (Fin 2)
  let D (b : Bool) := if b then {p ∈ Metric.ball (0 : E) 1 | 0 ≤ p 0} else Metric.ball (0 : E) 1
  ∀ (b : Bool) (K U : Set (D b)), IsCompact K → IsOpen U → K ⊆ U →
    ∃ S : Finset (Fin 3 → E), let J := ⋃ t ∈ S, convexHull ℝ (Set.range t)
      (∀ t ∈ S, AffineIndependent ℝ t) ∧ J ⊆ D b ∧
      K ⊆ interior ((Subtype.val : D b → E) ⁻¹' J) ∧ ((Subtype.val : D b → E) ⁻¹' J) ⊆ U := PlanarCompactPatch.finite_patch

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := PlanarCompactPatch.desk
