import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-!
# Encode the triangular faces and fuse adjacent disks

A common edge gives matching side labels on two face disks. Repeated fusion then acts
on signed lists of boundary edges independently of their barycentric coordinates.
-/
open Set
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-- Orient the three edges of each face and present the barycentric gluing by marked polygon disks. -/
def H1 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (r : ℝ) : D := ⟨Real.fourierChar r, (Real.fourierChar r).2.le⟩
  let P (w : List (List (ℕ × Bool))) := Quot (fun a b : Fin w.length × D =>
    ∃ (i : Fin (w.get a.1).length) (j : Fin (w.get b.1).length),
      (a.1 ≠ b.1 ∨ i.val ≠ j.val) ∧ ((w.get a.1).get i).1 = ((w.get b.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, a.2 = z ((i+t)/(w.get a.1).length) ∧ b.2 =
        z ((j + if ((w.get a.1).get i).2 = ((w.get b.1).get j).2 then (t:ℝ) else 1-t)/(w.get b.1).length))
    ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Finset (Finset V)),
    let T := {f : Finset V // f ∈ F}
    let C (f : T) := {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∀ v ∉ f.1, x v = 0}
    let G := Quot (fun a b : Σ f : T, C f => a.2.1 = b.2.1 ∧
      ∃ e : Finset V, e.card = 2 ∧ e ⊆ a.1.1 ∧ e ⊆ b.1.1)
    (∀ t ∈ F, t.card = 3) → F.Nonempty →
    (∀ e : Finset V, e.card = 2 → (F.filter (fun t => e ⊆ t)).card ≤ 2) →
    (∀ f g : {t : Finset V // t ∈ F},
      Relation.ReflTransGen (fun a b : {t : Finset V // t ∈ F} =>
        ∃ e : Finset V, e.card = 2 ∧ e ⊆ a.1 ∧ e ⊆ b.1) f g) →
    ∃ w : List (List (ℕ × Bool)), w ≠ [] ∧ (∀ u ∈ w, u.length = 3) ∧
      (∀ e, (w.flatten.filter (fun k => k.1 == e)).length ≤ 2) ∧
      (∀ i j : Fin w.length, Relation.ReflTransGen (fun i j : Fin w.length =>
        ∃ (e : ℕ) (a b : Bool), (e,a) ∈ w.get i ∧ (e,b) ∈ w.get j) i j) ∧ Nonempty (G ≃ₜ P w)

/-- Merge a finite connected family of marked triangles to one nonempty polygon word. -/
def H2 : Prop :=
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
  ∀ w : List (List (ℕ × Bool)), w ≠ [] → (∀ u ∈ w, u.length = 3) →
      (∀ e, (w.flatten.filter (fun k => k.1 == e)).length ≤ 2) →
      (∀ i j : Fin w.length, Relation.ReflTransGen (fun i j : Fin w.length =>
        ∃ (e : ℕ) (a b : Bool), (e,a) ∈ w.get i ∧ (e,b) ∈ w.get j) i j) →
    ∃ v : List (ℕ × Bool), v ≠ [] ∧ (∀ e, (v.filter (fun k => k.1 == e)).length ≤ 2) ∧ Nonempty (P w ≃ₜ Q v)

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro encode merge V _ _ F T C G cards ne bound dual
  obtain ⟨w,hw,h3,hcap,hd,⟨g⟩⟩ := encode V F cards ne bound dual
  obtain ⟨v,hv,hcv,⟨e⟩⟩ := merge w hw h3 hcap hd
  exact Or.inr ⟨v,hv,hcv,⟨g.trans e⟩⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
