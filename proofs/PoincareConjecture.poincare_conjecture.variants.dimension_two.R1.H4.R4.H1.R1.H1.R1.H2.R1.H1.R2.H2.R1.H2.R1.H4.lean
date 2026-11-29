import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1
import Mathlib

/-! Translating an interior chart mesh to positive first coordinate. -/
open Set Function Topology

theorem PlanarChartTranslate :
  let E := EuclideanSpace ℝ (Fin 2)
  let D (b : Bool) := if b then {p ∈ Metric.ball (0 : E) 1 | 0 ≤ p 0} else Metric.ball (0 : E) 1
  ∀ (b : Bool) (S : Finset (Fin 3 → E)), let J := ⋃ t ∈ S, convexHull ℝ (range t)
    (∀ t ∈ S, AffineIndependent ℝ t) → J ⊆ D b →
    ∃ (T : Finset (Fin 3 → E)) (a : E → E), let L := ⋃ t ∈ T, convexHull ℝ (range t)
      ∃ j : L ≃ₜ J, (∀ t ∈ T, AffineIndependent ℝ t) ∧ L ⊆ {z | 0 ≤ z 0} ∧
      (∀ z, (b = true ∧ (j z).1 0 = 0) ↔ z.1 0 = 0) ∧ (∀ z, a (j z).1 = z.1) ∧
      Injective a ∧ ∀ {V : Type} [Fintype V] (x : V → ℝ) (k : V → E), (∑ i, x i) = 1 →
        ∑ i, x i • a (k i) = a (∑ i, x i • k i) := by
  classical
  dsimp only
  intro b S
  let E := EuclideanSpace ℝ (Fin 2)
  let J := ⋃ t ∈ S, convexHull ℝ (range t)
  change (∀ t ∈ S, AffineIndependent ℝ t) → _ → _
  intro indep dom
  cases b with
  | true =>
    exact ⟨S,id,Homeomorph.refl J,indep,fun z hz => (dom hz).2,
      fun _ => ⟨And.right,fun h => ⟨rfl,h⟩⟩,fun _ => rfl,injective_id,fun _ _ _ => rfl⟩
  | false =>
    let v : E := !₂[2,0]
    let e := AffineEquiv.constVAdd ℝ E v
    let h := Homeomorph.addLeft v
    let T := S.image (fun t => e ∘ t)
    let L := ⋃ t ∈ T, convexHull ℝ (range t)
    have transHull (s : Set E) : e '' convexHull ℝ s = convexHull ℝ (e '' s) := e.toAffineMap.image_convexHull s
    have eq : h '' J = L := by
      ext z
      constructor
      · rintro ⟨y,hy,rfl⟩
        obtain ⟨t,ht,hy⟩ := mem_iUnion₂.mp hy
        refine mem_iUnion₂.mpr ⟨e ∘ t,Finset.mem_image_of_mem _ ht,?_⟩
        rw [Set.range_comp,←transHull]
        exact ⟨y,hy,rfl⟩
      · intro hz
        obtain ⟨t,ht,hz⟩ := mem_iUnion₂.mp hz
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
        rw [Set.range_comp,←transHull] at hz
        obtain ⟨y,hy,rfl⟩ := hz
        exact ⟨y,mem_iUnion₂.mpr ⟨u,hu,hy⟩,rfl⟩
    let j : L ≃ₜ J := (Homeomorph.setCongr eq.symm).trans (h.image J).symm
    have inv (z : L) : e (j z).1 = z.1 := by
      change h (h.symm z.1) = z.1
      exact h.apply_symm_apply _
    have positive (z : L) : 0 < z.1 0 := by
      let y := (j z).1
      have hy : ‖y‖ < 1 := by simpa [Metric.mem_ball,dist_zero_right,y] using dom (j z).2
      have habs := PiLp.norm_apply_le y 0
      rw [Real.norm_eq_abs] at habs
      have hy0 := (abs_lt.mp (lt_of_le_of_lt habs hy)).1
      have hz := congrArg (fun p : E => p 0) (inv z)
      change 2 + y 0 = z.1 0 at hz
      linarith
    refine ⟨T,e,j,?_,fun z hz => (positive ⟨z,hz⟩).le,
      fun z => by simp [(positive z).ne'],inv,e.injective,?_⟩
    · intro t ht
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
      exact e.affineIndependent_iff.mpr (indep u hu)
    · intro V fi x k hx
      change ∑ i, x i • (v + k i) = v + ∑ i, x i • k i
      simp only [smul_add,Finset.sum_add_distrib,←Finset.sum_smul,hx,one_smul]

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1.H4 := PlanarChartTranslate
