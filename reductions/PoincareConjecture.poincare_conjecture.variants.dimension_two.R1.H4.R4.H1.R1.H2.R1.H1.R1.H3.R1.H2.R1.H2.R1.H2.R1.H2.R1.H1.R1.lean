import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Exposing and contracting a dual edge

Moving and orienting two faces preserves the indexed quotient. Once their common
side is in the marked position, contraction acts directly on the finite dual graph.
-/
open Set
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-- Bring two adjacent faces to the front, with their shared side oppositely oriented. -/
def H1 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (r : ℝ) : D := ⟨Real.fourierChar r, (Real.fourierChar r).2.le⟩
  let P (w : List (List (ℕ × Bool))) := Quot (fun a b : Fin w.length × D =>
    ∃ (i : Fin (w.get a.1).length) (j : Fin (w.get b.1).length),
      (a.1 ≠ b.1 ∨ i.val ≠ j.val) ∧ ((w.get a.1).get i).1 = ((w.get b.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, a.2 = z ((i+t)/(w.get a.1).length) ∧ b.2 =
        z ((j + if ((w.get a.1).get i).2 = ((w.get b.1).get j).2 then (t:ℝ) else 1-t)/(w.get b.1).length))
  let Valid (w : List (List (ℕ × Bool))) := w ≠ [] ∧ (∀ u ∈ w, 3 ≤ u.length) ∧
    (∀ e, (w.flatten.filter (fun k => k.1 == e)).length ≤ 2) ∧
    ∀ i j : Fin w.length, Relation.ReflTransGen (fun i j : Fin w.length =>
      ∃ (e : ℕ) (a b : Bool), (e,a) ∈ w.get i ∧ (e,b) ∈ w.get j) i j
  ∀ w, Valid w → 1 < w.length →
    ∃ (u v : List (ℕ × Bool)) (e : ℕ) (rest : List (List (ℕ × Bool))),
      let a := (u++[(e,true)])::((e,false)::v)::rest
      a.length = w.length ∧ Valid a ∧ Nonempty (P w ≃ₜ P a)

/-- After the shared side is exposed, contraction preserves dual connectivity and all size bounds. -/
def H2 : Prop :=
  let Valid (w : List (List (ℕ × Bool))) := w ≠ [] ∧ (∀ u ∈ w, 3 ≤ u.length) ∧
    (∀ e, (w.flatten.filter (fun k => k.1 == e)).length ≤ 2) ∧
    ∀ i j : Fin w.length, Relation.ReflTransGen (fun i j : Fin w.length =>
      ∃ (e : ℕ) (a b : Bool), (e,a) ∈ w.get i ∧ (e,b) ∈ w.get j) i j
  ∀ (u v : List (ℕ × Bool)) (e : ℕ) (rest : List (List (ℕ × Bool))),
    Valid ((u++[(e,true)])::((e,false)::v)::rest) →
    0 < u.length ∧ 0 < v.length ∧ (∀ k ∈ u ++ v ++ rest.flatten, k.1 ≠ e) ∧ Valid ((u++v)::rest)

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro expose contract w hw hn
  obtain ⟨u,v,e,rest,hlen,hvalid,h⟩ := expose w hw hn
  obtain ⟨hu,hv,hfresh,hnew⟩ := contract u v e rest hvalid
  refine ⟨u,v,e,rest,hu,hv,hfresh,?_,hnew,h⟩
  simp only [List.length_cons] at hlen ⊢
  omega

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
