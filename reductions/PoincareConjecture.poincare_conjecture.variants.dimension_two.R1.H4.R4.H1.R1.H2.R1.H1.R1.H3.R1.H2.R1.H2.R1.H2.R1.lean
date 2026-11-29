import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Induct on the number of faces

Merging faces leaves at least three outer sides on every surviving face. The final
single face drops its now redundant face coordinate.
-/
open Set
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-- A presentation with only one face is the quotient of that single marked disk. -/
def H1 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (r : ℝ) : D := ⟨Real.fourierChar r, (Real.fourierChar r).2.le⟩
  let Q (w : List (ℕ × Bool)) := Quot (fun a b : D =>
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, a = z ((i+t)/w.length) ∧
      b = z ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length))
  let P (w : List (List (ℕ × Bool))) := Quot (fun a b : Fin w.length × D =>
    ∃ (i : Fin (w.get a.1).length) (j : Fin (w.get b.1).length),
      (a.1 ≠ b.1 ∨ i.val ≠ j.val) ∧ ((w.get a.1).get i).1 = ((w.get b.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, a.2 = z ((i+t)/(w.get a.1).length) ∧ b.2 =
        z ((j + if ((w.get a.1).get i).2 = ((w.get b.1).get j).2 then (t:ℝ) else 1-t)/(w.get b.1).length))
  ∀ u : List (ℕ × Bool), Nonempty (P [u] ≃ₜ Q u)

/-- Fuse two adjacent polygons while keeping every surviving face and side identification. -/
def H2 : Prop :=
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
    ∃ v, v.length < w.length ∧ Valid v ∧ Nonempty (P w ≃ₜ P v)

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro single merge
  let D := Metric.closedBall (0 : ℂ) 1
  let z (r : ℝ) : D := ⟨Real.fourierChar r, (Real.fourierChar r).2.le⟩
  let Q (w : List (ℕ × Bool)) := Quot (fun a b : D =>
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, a = z ((i+t)/w.length) ∧
      b = z ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length))
  let P (w : List (List (ℕ × Bool))) := Quot (fun a b : Fin w.length × D =>
    ∃ (i : Fin (w.get a.1).length) (j : Fin (w.get b.1).length),
      (a.1 ≠ b.1 ∨ i.val ≠ j.val) ∧ ((w.get a.1).get i).1 = ((w.get b.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, a.2 = z ((i+t)/(w.get a.1).length) ∧ b.2 =
        z ((j + if ((w.get a.1).get i).2 = ((w.get b.1).get j).2 then (t:ℝ) else 1-t)/(w.get b.1).length))
  let Valid (w : List (List (ℕ × Bool))) := w ≠ [] ∧ (∀ u ∈ w, 3 ≤ u.length) ∧
    (∀ e, (w.flatten.filter (fun k => k.1 == e)).length ≤ 2) ∧
    ∀ i j : Fin w.length, Relation.ReflTransGen (fun i j : Fin w.length =>
      ∃ (e : ℕ) (a b : Bool), (e,a) ∈ w.get i ∧ (e,b) ∈ w.get j) i j
  have finish (w : List (List (ℕ × Bool))) (hw : Valid w) :
      ∃ v : List (ℕ × Bool), v ≠ [] ∧ (∀ e, (v.filter (fun k => k.1 == e)).length ≤ 2) ∧ Nonempty (P w ≃ₜ Q v) := by
    induction w using (measure List.length).wf.induction with
    | h w ih =>
      by_cases hm : 1<w.length
      · obtain ⟨v,hlt,hv,⟨E⟩⟩ := merge w hw hm
        obtain ⟨u,hu,hcu,⟨g⟩⟩ := ih v hlt hv
        exact ⟨u,hu,hcu,⟨E.trans g⟩⟩
      · obtain ⟨hne,hge,hce,_⟩ := hw
        rcases w with _|⟨u,w⟩
        · contradiction
        · rcases w with _|⟨t,w⟩
          · refine ⟨u,?_,?_,single u⟩
            · have hg := hge u (by simp)
              intro hh
              simp [hh] at hg
            · simpa using hce
          · simp at hm
  intro w hw htr hc hd
  exact finish w ⟨hw,fun u hu => (htr u hu).ge,hc,hd⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
