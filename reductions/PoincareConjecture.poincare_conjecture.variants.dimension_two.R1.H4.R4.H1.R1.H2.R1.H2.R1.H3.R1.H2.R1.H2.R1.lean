import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

open Set
namespace CanonicalCrosscapBlocks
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



private def spelling (p : ℕ) (w : List (ℕ × Bool)) : Prop :=
  w.length = 2*p ∧ ∀ i j : Fin w.length, i ≠ j →
    ((w.get i).1 = (w.get j).1 ↔ i.val / 2 = j.val / 2) ∧
    ((w.get i).1 = (w.get j).1 → (w.get i).2 = (w.get j).2)

private def model {D : Type} (z : ℝ → D) (p : ℕ) (x y : D) :=
  ∃ q : Fin p, ∃ t : unitInterval, x = z ((2*q+t)/(2*p)) ∧
    y = z ((2*q+1+t)/(2*p))

theorem comparison {D : Type} [TopologicalSpace D] (z : ℝ → D) (p : ℕ)
    (w : List (ℕ × Bool)) (h : spelling p w) :
    Nonempty (Quot (rel z w) ≃ₜ Quot (model z p)) := by
  obtain ⟨hlen,cert⟩ := h
  have denom : (w.length : ℝ) = 2*(p:ℝ) := by exact_mod_cast hlen
  obtain ⟨e⟩ := symmetricQuot (model z p)
  refine ⟨(Homeomorph.Quot.congrRight (r' := fun x y => model z p x y ∨ model z p y x) ?_).trans e⟩
  intro x y
  constructor
  · rintro ⟨i,j,ne,he,t,rfl,rfl⟩
    obtain ⟨h₁,h₂⟩ := cert i j ne
    rw [if_pos (h₂ he)]
    have same := h₁.mp he
    have hne : i.val ≠ j.val := fun eq => ne (Fin.ext eq)
    let q : Fin p := ⟨i.val/2,by have := i.isLt; omega⟩
    have pos : (i.val=2*q.val ∧ j.val=2*q.val+1) ∨ (j.val=2*q.val ∧ i.val=2*q.val+1) := by
      dsimp [q]; omega
    rcases pos with ⟨hi,hj⟩|⟨hj,hi⟩
    · refine Or.inl ⟨q,t,?_,?_⟩ <;> simp [hi,hj,denom]
    · refine Or.inr ⟨q,t,?_,?_⟩ <;> simp [hi,hj,denom]
  · have forward (q : Fin p) (t : unitInterval) :
        rel z w (z ((2*q+t)/(2*p))) (z ((2*q+1+t)/(2*p))) ∧
        rel z w (z ((2*q+1+t)/(2*p))) (z ((2*q+t)/(2*p))) := by
      let i : Fin w.length := ⟨2*q.val,by have := q.isLt; omega⟩
      let j : Fin w.length := ⟨2*q.val+1,by have := q.isLt; omega⟩
      have ne : i ≠ j := by intro h; have := congrArg Fin.val h; dsimp [i,j] at this; omega
      obtain ⟨h₁,h₂⟩ := cert i j ne
      have he := h₁.mpr (by dsimp [i,j]; omega)
      constructor
      · refine ⟨i,j,ne,he,t,?_,?_⟩ <;> simp only [if_pos (h₂ he),denom] <;> simp [i,j]
      · refine ⟨j,i,ne.symm,he.symm,t,?_,?_⟩ <;> simp only [if_pos (h₂ he).symm,denom] <;> simp [i,j]
    rintro (⟨q,t,rfl,rfl⟩|⟨q,t,rfl,rfl⟩)
    · exact (forward q t).1
    · exact (forward q t).2

end CanonicalCrosscapBlocks

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
/-- A crosscap block followed by a word containing an unpaired edge. -/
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
  ∀ (a : ℕ × Bool) (s : List (ℕ × Bool)), s ≠ [] →
    (∀ e, ((a :: a :: s).filter (fun k => k.1 == e)).length ≤ 2) →
    let w := a :: a :: s
    (∃ i : Fin w.length, ∀ j : Fin w.length, (w.get i).1 = (w.get j).1 → i = j) →
    Nonempty (Q (a :: a :: s) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    ∃ (o : Bool) (p n : ℕ), (1 ≤ p ∨ o = true ∧ 1 ≤ n) ∧ Nonempty (Q (a :: a :: s) ≃ₜ Quot (R o p n))
/-- In the closed case it remains to classify the words which are not already an sequence of crosscap blocks. -/
def H2 : Prop :=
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
  ∀ (a : ℕ × Bool) (s : List (ℕ × Bool)), s ≠ [] →
    (∀ e, ((a :: a :: s).filter (fun k => k.1 == e)).length ≤ 2) →
    let w := a :: a :: s
    (∀ i : Fin w.length, ∃ j : Fin w.length, i ≠ j ∧ (w.get i).1 = (w.get j).1) →
    ¬ (∃ p : ℕ, w.length = 2*p ∧ ∀ i j : Fin w.length, i ≠ j →
        ((w.get i).1 = (w.get j).1 ↔ i.val / 2 = j.val / 2) ∧
        ((w.get i).1 = (w.get j).1 → (w.get i).2 = (w.get j).2)) →
    Nonempty (Q (a :: a :: s) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    ∃ (o : Bool) (p n : ℕ), (1 ≤ p ∨ o = true ∧ 1 ≤ n) ∧ Nonempty (Q (a :: a :: s) ≃ₜ Quot (R o p n))

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro boundary closed a s hs cap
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
  let w := a :: a :: s
  by_cases hn : ∃ p, CanonicalCrosscapBlocks.spelling p w
  · obtain ⟨p,hn⟩ := hn
    have hp := hn.1
    simp [w] at hp
    have pos : 1 ≤ p := by omega
    obtain ⟨f⟩ := CanonicalCrosscapBlocks.comparison z p w hn
    have hr (x y : D) : CanonicalCrosscapBlocks.model z p x y ↔ R false p 0 x y := by
      constructor
      · rintro ⟨i,t,h⟩
        exact Or.inl ⟨i,t,by simpa [R] using h⟩
      · rintro (⟨i,t,h⟩|⟨i,_⟩)
        · exact ⟨i,t,by simpa [R] using h⟩
        · exact Fin.elim0 i
    exact Or.inr ⟨false,p,0,Or.inl pos,⟨f.trans (Homeomorph.Quot.congrRight hr)⟩⟩
  · by_cases hf : ∃ i : Fin w.length, ∀ j : Fin w.length, (w.get i).1 = (w.get j).1 → i = j
    · exact boundary a s hs cap hf
    · push Not at hf
      exact closed a s hs cap (fun i => by
        obtain ⟨j,he,ne⟩ := hf i
        exact ⟨j,ne,he⟩) hn

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
