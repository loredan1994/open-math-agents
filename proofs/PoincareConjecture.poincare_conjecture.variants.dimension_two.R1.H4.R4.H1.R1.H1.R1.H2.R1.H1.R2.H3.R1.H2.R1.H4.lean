import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H2_R1
import Mathlib

/-! Relabeling barycentric coordinates along an injection. -/
open Set Function

namespace ExteriorReindex
abbrev X (V : Type) [Fintype V] (F : Finset (Finset V)) := {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ i ∉ t, x i = 0}

noncomputable def push {V W : Type} [Fintype V] [DecidableEq W] (e : V ↪ W) (x : V → ℝ) (w : W) :=
  ∑ i, if e i = w then x i else 0

theorem push_at {V W : Type} [Fintype V] [DecidableEq W] (e : V ↪ W) (x : V → ℝ) (v : V) :
    push e x (e v) = x v := by
  classical
  simp [push, e.injective.eq_iff]

theorem push_off {V W : Type} [Fintype V] [DecidableEq W] (e : V ↪ W) (x : V → ℝ)
    {s : Finset V} (h : ∀ i ∉ s, x i = 0) {w : W} (hw : w ∉ s.map e) : push e x w = 0 := by
  unfold push
  apply Finset.sum_eq_zero
  intro v _
  by_cases hv : e v = w
  · exact if_pos hv ▸ h v (fun h' ↦ hw (Finset.mem_map.mpr ⟨v,h',hv⟩))
  · exact if_neg hv

theorem push_sum {V W : Type} [Fintype V] [Fintype W] [DecidableEq W] (e : V ↪ W) (x : V → ℝ) :
    ∑ w, push e x w = ∑ i, x i := by
  unfold push
  rw [Finset.sum_comm]
  simp

theorem mainReindex : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H2_R1.H4 := by
  intro V W vf wf vd wd e F
  classical
  let T := F.image (fun t ↦ t.map e)
  have retract (x : X W T) : push e (fun v ↦ x.1 (e v)) = x.1 := by
    funext w
    by_cases hw : ∃ v, e v = w
    · obtain ⟨v,rfl⟩ := hw
      exact push_at e _ v
    · obtain ⟨t,ht,hx⟩ := x.2.2
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ht
      have h0 := hx w (fun h ↦ let ⟨v,_,he⟩ := Finset.mem_map.mp h; hw ⟨v,he⟩)
      rw [h0]
      unfold push
      exact Finset.sum_eq_zero fun v _ ↦ if_neg (fun h ↦ hw ⟨v,h⟩)
  let restrict (x : X W T) : X V F := by
    refine ⟨fun v ↦ x.1 (e v), ?_⟩
    obtain ⟨t,ht,hx⟩ := x.2.2
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    refine ⟨⟨fun v ↦ x.2.1.1 _, ?_⟩, s, hs, ?_⟩
    · rw [← push_sum e, retract]
      exact x.2.1.2
    · intro v hv
      apply hx
      simpa using hv
  let extend (x : X V F) : X W T := by
    refine ⟨push e x.1, ?_⟩
    obtain ⟨s,hs,hx⟩ := x.2.2
    refine ⟨⟨?_, by rw [push_sum]; exact x.2.1.2⟩,s.map e,Finset.mem_image.mpr ⟨s,hs,rfl⟩,?_⟩
    · intro w
      apply Finset.sum_nonneg
      intro v _
      split <;> first | exact x.2.1.1 v | exact le_rfl
    · exact fun w hw ↦ push_off e x.1 hx hw
  let H : X W T ≃ₜ X V F := {
    toFun := restrict, invFun := extend
    left_inv := fun x ↦ Subtype.ext (retract x)
    right_inv := fun x ↦ Subtype.ext (funext fun v ↦ push_at e x.1 v)
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact continuous_pi fun v ↦ (continuous_apply (e v)).comp continuous_subtype_val
    continuous_invFun := by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro w
      apply continuous_finsetSum
      intro v _
      change Continuous (fun x : X V F ↦ if e v = w then x.1 v else 0)
      by_cases h : e v = w
      · simp only [if_pos h]
        exact (continuous_apply v).comp continuous_subtype_val
      · simp only [if_neg h]
        exact continuous_const }
  refine ⟨H, fun x ↦ (retract x).symm, ?_⟩
  intro B hB t ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨d, hd, hc, hb⟩ := hB s hs
  refine ⟨d.map e, Finset.map_subset_map.mpr hd, by simpa using hc, ?_⟩
  intro x hx
  have hx' : ∀ v ∉ s, (H x).1 v = 0 := fun v hv ↦ hx (e v) (by simpa using hv)
  rw [Set.mem_preimage, hb (H x) hx']
  constructor
  · intro h w hw
    exact ((congrFun (retract x) w).symm.trans (push_off e _ h hw))
  · intro h v hv
    exact h (e v) (by simpa using hv)

end ExteriorReindex
theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H2_R1.H4 := ExteriorReindex.mainReindex
