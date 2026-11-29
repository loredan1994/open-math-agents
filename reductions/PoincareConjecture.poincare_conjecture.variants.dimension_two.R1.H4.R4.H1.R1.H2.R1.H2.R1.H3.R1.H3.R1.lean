import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-! Classification of a crossed pair of polygon sides. An empty residual word gives the usual four-side torus polygon. -/
open Set
namespace SurfaceHandleSquare
private theorem symmetricQuot {X : Type} [TopologicalSpace X] (r : X → X → Prop) :
    Nonempty (Quot (fun x y => r x y ∨ r y x) ≃ₜ Quot r) := by
  let s (x y : X) := r x y ∨ r y x
  let f : Quot s → Quot r := Quot.lift (Quot.mk r)
    (fun _ _ h => h.elim (fun hr => Quot.sound hr) (fun hr => (Quot.sound hr).symm))
  let g : Quot r → Quot s := Quot.lift (Quot.mk s) (fun _ _ h => Quot.sound (Or.inl h : s _ _))
  exact ⟨{
    toFun := f
    invFun := g
    left_inv := fun a => Quot.inductionOn a (fun _ => rfl)
    right_inv := fun a => Quot.inductionOn a (fun _ => rfl)
    continuous_toFun := continuous_quot_lift _ continuous_quot_mk
    continuous_invFun := continuous_quot_lift _ continuous_quot_mk
  }⟩


private def rel {D : Type} (z : ℝ → D) (w : List (ℕ × Bool)) (x y : D) :=
  ∃ i j : Fin w.length, i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : unitInterval, x = z ((i+t)/w.length) ∧
      y = z ((j+if (w.get i).2 = (w.get j).2 then (t:ℝ) else 1-t)/w.length)

private def torus {D : Type} (z : ℝ → D) (x y : D) :=
  ∃ t : unitInterval, (x = z (t/4) ∧ y = z ((3-(t:ℝ))/4)) ∨
    (x = z ((1+t)/4) ∧ y = z ((4-(t:ℝ))/4))

theorem square {D : Type} [TopologicalSpace D] (z : ℝ → D)
    (a b : ℕ) (sa sb : Bool) (ne : a ≠ b) :
    Nonempty (Quot (rel z [(a,sa),(b,sb),(a,!sa),(b,!sb)]) ≃ₜ Quot (torus z)) := by
  obtain ⟨e⟩ := symmetricQuot (torus z)
  refine ⟨(Homeomorph.Quot.congrRight (r' := fun x y => torus z x y ∨ torus z y x) ?_).trans e⟩
  intro x y
  have opposite (s : Bool) : s ≠ !s := by cases s <;> decide
  constructor
  · rintro ⟨i,j,hij,he,t,rfl,rfl⟩
    fin_cases i <;> fin_cases j <;> simp_all [rel, opposite, Ne.symm]
    · refine Or.inl ⟨t, Or.inl ⟨?_,?_⟩⟩ <;> congr 1 <;> ring
    · refine Or.inl ⟨t, Or.inr ⟨?_,?_⟩⟩ <;> congr 1 <;> ring
    · refine Or.inr ⟨unitInterval.symm t, Or.inl ⟨?_,?_⟩⟩ <;> congr 1 <;> simp [unitInterval.symm] <;> ring
    · refine Or.inr ⟨unitInterval.symm t, Or.inr ⟨?_,?_⟩⟩ <;> congr 1 <;> simp [unitInterval.symm] <;> ring
  · rintro (⟨t,h|h⟩|⟨t,h|h⟩) <;> obtain ⟨rfl,rfl⟩ := h
    · refine ⟨0,2,(show (0:Fin 4) ≠ 2 by decide),rfl,t,?_,?_⟩ <;> simp [opposite] <;> congr 1 <;> ring
    · refine ⟨1,3,(show (1:Fin 4) ≠ 3 by decide),rfl,t,?_,?_⟩ <;> simp [opposite] <;> congr 1 <;> ring
    · refine ⟨2,0,(show (2:Fin 4) ≠ 0 by decide),rfl,unitInterval.symm t,?_,?_⟩ <;> simp [opposite,unitInterval.symm] <;> congr 1 <;> ring
    · refine ⟨3,1,(show (3:Fin 4) ≠ 1 by decide),rfl,unitInterval.symm t,?_,?_⟩ <;> simp [opposite,unitInterval.symm] <;> congr 1 <;> ring

end SurfaceHandleSquare

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
/-- Handle a crossed word containing a same-sign pair. -/
def H1 : Prop :=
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
    (∃ i k j l : Fin w.length, i < k ∧ k < j ∧ j < l ∧
      (w.get i).1 = (w.get j).1 ∧ (w.get k).1 = (w.get l).1 ∧ (w.get i).1 ≠ (w.get k).1) →
    (∃ i j : Fin w.length, i ≠ j ∧ w.get i = w.get j) →
    Nonempty (Q w ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    ∃ (o : Bool) (p n : ℕ), (1 ≤ p ∨ o = true ∧ 1 ≤ n) ∧ Nonempty (Q w ≃ₜ Quot (R o p n))

/-- Gather two interleaved pairs of opposite orientations into a handle block. -/
def H2 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let Q (w : List (ℕ × Bool)) := Quot (fun a b : D =>
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, a = z ((i+t)/w.length) ∧
      b = z ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length))
  ∀ w : List (ℕ × Bool), w ≠ [] → (∀ e, (w.filter (fun s => s.1 == e)).length ≤ 2) →
    (∀ (l r : List (ℕ × Bool)) (e : ℕ) (b : Bool), w ≠ l ++ (e,b) :: (e,!b) :: r) →
    (∃ i k j l : Fin w.length, i < k ∧ k < j ∧ j < l ∧
      (w.get i).1 = (w.get j).1 ∧ (w.get k).1 = (w.get l).1 ∧ (w.get i).1 ≠ (w.get k).1) →
    (∀ i j : Fin w.length, i ≠ j → w.get i ≠ w.get j) →
    ∃ (a b : ℕ) (sa sb : Bool) (s : List (ℕ × Bool)), a ≠ b ∧
      (∀ e, (([(a,sa),(b,sb),(a,!sa),(b,!sb)] ++ s).filter (fun k => k.1 == e)).length ≤ 2) ∧
      Nonempty (Q w ≃ₜ Q ([(a,sa),(b,sb),(a,!sa),(b,!sb)] ++ s))

/-- Classify a handle block with a nonempty remainder. -/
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
  ∀ (a b : ℕ) (sa sb : Bool) (s : List (ℕ × Bool)), a ≠ b → s ≠ [] →
    (∀ e, (([(a,sa),(b,sb),(a,!sa),(b,!sb)] ++ s).filter (fun k => k.1 == e)).length ≤ 2) →
    Nonempty (Q ([(a,sa),(b,sb),(a,!sa),(b,!sb)] ++ s) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    ∃ (o : Bool) (p n : ℕ), (1 ≤ p ∨ o = true ∧ 1 ≤ n) ∧ Nonempty (Q ([(a,sa),(b,sb),(a,!sa),(b,!sb)] ++ s) ≃ₜ Quot (R o p n))

theorem main : H1 → H2 → H3 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro same gather classify w hw cap reduced cross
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
  by_cases duplicate : ∃ i j : Fin w.length, i ≠ j ∧ w.get i = w.get j
  · exact same w hw cap reduced cross duplicate
  push Not at duplicate
  obtain ⟨a,b,sa,sb,s,hab,hcap,⟨e⟩⟩ := gather w hw cap reduced cross duplicate
  by_cases empty : s = []
  · subst s
    obtain ⟨f⟩ := SurfaceHandleSquare.square z a b sa sb hab
    have hrel (u v : D) : SurfaceHandleSquare.torus z u v ↔ R true 1 0 u v := by
      constructor
      · rintro ⟨t,ht⟩
        exact Or.inl ⟨0,t,by simpa [R] using ht⟩
      · rintro (⟨i,t,h⟩|⟨i,_⟩)
        · fin_cases i
          exact ⟨t,by simpa [R] using h⟩
        · exact Fin.elim0 i
    exact Or.inr ⟨true,1,0,Or.inl (by decide),⟨(e.trans f).trans (Homeomorph.Quot.congrRight hrel)⟩⟩
  · rcases classify a b sa sb s hab empty hcap with hf | ⟨o,p,n,h,⟨f⟩⟩
    · obtain ⟨f⟩ := hf
      exact Or.inl ⟨e.trans f⟩
    · exact Or.inr ⟨o,p,n,h,⟨e.trans f⟩⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
