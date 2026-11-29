import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1
import Mathlib

/-!
# Cancel adjacent inverse letters of a polygonal surface word

A pair of consecutive inverse letters folds two adjacent boundary sides together.
An isolated inverse pair gives a sphere. Inside a longer polygon such a fold can be
removed; repeated cancellation terminates because the boundary length decreases.
-/
open Set Topology
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1

/-- The disk with two oppositely oriented copies of a single side on its boundary is a sphere. -/
def H1 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (r : ℝ) : D := ⟨Real.fourierChar r, (Real.fourierChar r).2.le⟩
  let Q (w : List (ℕ × Bool)) := Quot (fun a b : D =>
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, a = z ((i+t)/w.length) ∧
      b = z ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length))
  ∀ (e : ℕ) (b : Bool), Nonempty (Q [(e,b),(e,!b)] ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- In a longer polygon an adjacent inverse pair can be removed without changing the surface. -/
def H2 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (r : ℝ) : D := ⟨Real.fourierChar r, (Real.fourierChar r).2.le⟩
  let Q (w : List (ℕ × Bool)) := Quot (fun a b : D =>
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, a = z ((i+t)/w.length) ∧
      b = z ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length))
  ∀ (l r : List (ℕ × Bool)) (e : ℕ) (b : Bool),
    let w := l ++ (e,b) :: (e,!b) :: r
    (l ≠ [] ∨ r ≠ []) → (∀ a, (w.filter (fun s => s.1 == a)).length ≤ 2) →
    ∃ v : List (ℕ × Bool), v.length < w.length ∧ v ≠ [] ∧
      (∀ a, (v.filter (fun s => s.1 == a)).length ≤ 2) ∧ Nonempty (Q w ≃ₜ Q v)

/-- Classify the remaining nonempty paired words with no adjacent inverse pair. -/
def H3 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let R (o : Bool) (p n : ℕ) (u v : D) :=
    let d : ℝ := (if o then 4 else 2) * p + 3 * n
    let edge (s t : ℝ) := u = z (s / d) ∧ v = z (t / d)
    (∃ (i : Fin p) (x : Icc (0 : ℝ) 1), if o then
        edge (4 * i + x) (4 * i + 3 - x) ∨ edge (4 * i + 1 + x) (4 * i + 4 - x)
      else edge (2 * i + x) (2 * i + 1 + x)) ∨
      ∃ (i : Fin n) (x : Icc (0 : ℝ) 1), edge (-(3 * i + x)) (-(3 * i + 3 - x))
  let Q (w : List (ℕ × Bool)) := Quot (fun a b : D =>
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, a = z ((i+t)/w.length) ∧
      b = z ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length))
  ∀ w : List (ℕ × Bool), w ≠ [] → (∀ e, (w.filter (fun s => s.1 == e)).length ≤ 2) →
    (∀ (l r : List (ℕ × Bool)) (e : ℕ) (b : Bool), w ≠ l ++ (e,b) :: (e,!b) :: r) →
    Nonempty (Q w ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    ∃ (o : Bool) (p n : ℕ), (1 ≤ p ∨ o = true ∧ 1 ≤ n) ∧ Nonempty (Q w ≃ₜ Quot (R o p n))

theorem main : H1 → H2 → H3 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1.H2 := by
  intro bigon shorten normal
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let R (o : Bool) (p n : ℕ) (u v : D) :=
    let d : ℝ := (if o then 4 else 2) * p + 3 * n
    let edge (s t : ℝ) := u = z (s / d) ∧ v = z (t / d)
    (∃ (i : Fin p) (x : Icc (0 : ℝ) 1), if o then
        edge (4 * i + x) (4 * i + 3 - x) ∨ edge (4 * i + 1 + x) (4 * i + 4 - x)
      else edge (2 * i + x) (2 * i + 1 + x)) ∨
      ∃ (i : Fin n) (x : Icc (0 : ℝ) 1), edge (-(3 * i + x)) (-(3 * i + 3 - x))
  let Q (w : List (ℕ × Bool)) := Quot (fun a b : D =>
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, a = z ((i+t)/w.length) ∧
      b = z ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length))
  change ∀ w : List (ℕ × Bool), w ≠ [] → (∀ e, (w.filter (fun s => s.1 == e)).length ≤ 2) →
    Nonempty (Q w ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    ∃ (o : Bool) (p n : ℕ), (1 ≤ p ∨ o = true ∧ 1 ≤ n) ∧ Nonempty (Q w ≃ₜ Quot (R o p n))
  classical
  intro w
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    intro hw hcap
    by_cases adjacent : ∃ (l r : List (ℕ × Bool)) (e : ℕ) (b : Bool), w = l ++ (e,b) :: (e,!b) :: r
    · obtain ⟨l,r,e,b,rfl⟩ := adjacent
      by_cases hrest : l ≠ [] ∨ r ≠ []
      · obtain ⟨v,hlt,hv,hcapv,⟨E⟩⟩ := shorten l r e b hrest hcap
        rcases ih v hlt hv hcapv with hs | ⟨o,p,n,hpar,⟨g⟩⟩
        · exact Or.inl (hs.map fun g => E.trans g)
        · exact Or.inr ⟨o,p,n,hpar,⟨E.trans g⟩⟩
      · push_neg at hrest
        obtain ⟨rfl,rfl⟩ := hrest
        exact Or.inl (bigon e b)
    · exact normal w hw hcap (by simpa only [not_exists] using adjacent)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1
