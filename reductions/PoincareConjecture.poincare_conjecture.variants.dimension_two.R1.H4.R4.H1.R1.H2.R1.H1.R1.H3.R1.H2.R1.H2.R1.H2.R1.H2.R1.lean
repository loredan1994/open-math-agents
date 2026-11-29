import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Expose one common edge and fuse its polygon disks

A shared edge can be placed last on one face and first on the other, with opposite
orientations. Removing this seam then preserves every remaining face identification.
-/
open Set
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Choose adjacent faces and rotate their common side into opposite, end-to-start positions. -/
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
      0 < u.length ∧ 0 < v.length ∧ (∀ k ∈ u ++ v ++ rest.flatten, k.1 ≠ e) ∧
      ((u++v)::rest).length < w.length ∧ Valid ((u++v)::rest) ∧
      Nonempty (P w ≃ₜ P ((u++[(e,true)])::((e,false)::v)::rest))

/-- Two marked disks sharing an oppositely oriented side can be merged in any ambient family. -/
def H2 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (r : ℝ) : D := ⟨Real.fourierChar r, (Real.fourierChar r).2.le⟩
  let P (w : List (List (ℕ × Bool))) := Quot (fun a b : Fin w.length × D =>
    ∃ (i : Fin (w.get a.1).length) (j : Fin (w.get b.1).length),
      (a.1 ≠ b.1 ∨ i.val ≠ j.val) ∧ ((w.get a.1).get i).1 = ((w.get b.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, a.2 = z ((i+t)/(w.get a.1).length) ∧ b.2 =
        z ((j + if ((w.get a.1).get i).2 = ((w.get b.1).get j).2 then (t:ℝ) else 1-t)/(w.get b.1).length))
  ∀ (u v : List (ℕ × Bool)) (e : ℕ) (rest : List (List (ℕ × Bool))),
    0 < u.length → 0 < v.length → (∀ k ∈ u ++ v ++ rest.flatten, k.1 ≠ e) →
    Nonempty (P ((u++[(e,true)])::((e,false)::v)::rest) ≃ₜ P ((u++v)::rest))

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro choose fuse w hw hn
  obtain ⟨u,v,e,rest,hu,hv,fresh,hlt,hvalid,⟨h⟩⟩ := choose w hw hn
  obtain ⟨g⟩ := fuse u v e rest hu hv fresh
  exact ⟨_,hlt,hvalid,⟨h.trans g⟩⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
