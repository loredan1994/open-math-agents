import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1
import Mathlib

/-! Compact model-chart collars. -/
open Set Topology

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1.H3 := by
  intro b r hr
  let E := EuclideanSpace ℝ (Fin 2)
  let D := if b then {p ∈ Metric.ball (0 : E) 1 | 0 ≤ p 0} else Metric.ball (0 : E) 1
  let C : Set E := Metric.closedBall 0 r ∩ {p | b = true → 0 ≤ p 0}
  have cclosed : IsClosed {p : E | b = true → 0 ≤ p 0} := by
    cases b with
    | false => simpa using (isClosed_univ : IsClosed (Set.univ : Set E))
    | true => simpa using (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0))
  have cc : IsCompact C := (isCompact_closedBall (0 : E) r).inter_right cclosed
  have eq : {p : D | p.1 ∈ Metric.closedBall 0 r} = (Subtype.val : D → E) ⁻¹' C := by
    ext p
    constructor
    · intro hp
      refine ⟨hp,?_⟩
      intro hb
      subst b
      exact p.2.2
    · exact And.left
  rw [eq]
  apply IsEmbedding.subtypeVal.isInducing.isCompact_preimage' cc
  rintro p ⟨hp,hb⟩
  have hball := Metric.closedBall_subset_ball hr hp
  refine ⟨⟨p,?_⟩,rfl⟩
  cases b with
  | false => exact hball
  | true => exact ⟨hball,hb rfl⟩
