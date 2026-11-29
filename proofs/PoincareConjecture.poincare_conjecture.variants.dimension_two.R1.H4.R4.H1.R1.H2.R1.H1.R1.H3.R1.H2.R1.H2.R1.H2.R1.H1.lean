import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Drop the face index on a one-face polygonal gluing. -/
open Set

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
