import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

open Set
namespace CanonicalHoleBlocks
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




/-- Each consecutive triple spells a cut leading to one boundary circle:
the middle side is free and the two outside sides are glued in opposite directions. -/
private def spelling (n : ℕ) (w : List (ℕ × Bool)) : Prop :=
  w.length = 3*n ∧ ∀ i j : Fin w.length, i ≠ j →
    ((w.get i).1 = (w.get j).1 ↔ i.val/3=j.val/3 ∧ i.val%3 ≠ 1 ∧ j.val%3 ≠ 1) ∧
    ((w.get i).1 = (w.get j).1 → (w.get i).2 ≠ (w.get j).2)

private def model {D : Type} (z : ℝ → D) (n : ℕ) (x y : D) :=
  ∃ q : Fin n, ∃ t : unitInterval, x = z ((3*q+t)/(3*n)) ∧
    y = z ((3*q+3-(t:ℝ))/(3*n))

theorem comparison {D : Type} [TopologicalSpace D] (z : ℝ → D) (n : ℕ)
    (w : List (ℕ × Bool)) (h : spelling n w) :
    Nonempty (Quot (rel z w) ≃ₜ Quot (model z n)) := by
  obtain ⟨hlen,cert⟩ := h
  have denom : (w.length : ℝ) = 3*(n:ℝ) := by exact_mod_cast hlen
  obtain ⟨e⟩ := symmetricQuot (model z n)
  refine ⟨(Homeomorph.Quot.congrRight (r' := fun x y => model z n x y ∨ model z n y x) ?_).trans e⟩
  intro x y
  constructor
  · rintro ⟨i,j,ne,he,t,rfl,rfl⟩
    obtain ⟨h₁,h₂⟩ := cert i j ne
    rw [if_neg (h₂ he)]
    obtain ⟨hd,hi',hj'⟩ := h₁.mp he
    have hne : i.val ≠ j.val := fun eq => ne (Fin.ext eq)
    let q : Fin n := ⟨i.val/3,by have := i.isLt; omega⟩
    have pos : (i.val=3*q.val ∧ j.val=3*q.val+2) ∨ (j.val=3*q.val ∧ i.val=3*q.val+2) := by
      dsimp [q]; omega
    rcases pos with ⟨hi,hj⟩|⟨hj,hi⟩
    · refine Or.inl ⟨q,t,?_,?_⟩ <;> simp [hi,hj,denom] <;> congr 1 <;> ring
    · refine Or.inr ⟨q,unitInterval.symm t,?_,?_⟩ <;> simp [hi,hj,denom,unitInterval.symm] <;> congr 1 <;> ring
  · have forward (q : Fin n) (t : unitInterval) :
        rel z w (z ((3*q+t)/(3*n))) (z ((3*q+3-(t:ℝ))/(3*n))) ∧
        rel z w (z ((3*q+3-(t:ℝ))/(3*n))) (z ((3*q+t)/(3*n))) := by
      let i : Fin w.length := ⟨3*q.val,by have := q.isLt; omega⟩
      let j : Fin w.length := ⟨3*q.val+2,by have := q.isLt; omega⟩
      have ne : i ≠ j := by intro h; have := congrArg Fin.val h; dsimp [i,j] at this; omega
      obtain ⟨h₁,h₂⟩ := cert i j ne
      have he := h₁.mpr (by dsimp [i,j]; omega)
      constructor
      · refine ⟨i,j,ne,he,t,?_,?_⟩ <;> simp only [if_neg (h₂ he),denom] <;> simp [i,j] <;> congr 1 <;> ring
      · refine ⟨j,i,ne.symm,he.symm,unitInterval.symm t,?_,?_⟩ <;> simp only [if_neg (h₂ he).symm,denom] <;> simp [i,j,unitInterval.symm] <;> congr 1 <;> ring
    rintro (⟨q,t,rfl,rfl⟩|⟨q,t,rfl,rfl⟩)
    · exact (forward q t).1
    · exact (forward q t).2


private abbrev D := Metric.closedBall (0 : ℂ) 1
private noncomputable def z (t : ℝ) : D := ⟨Real.fourierChar t,(Real.fourierChar t).2.le⟩

private noncomputable def reflect : D ≃ₜ D where
  toFun x := ⟨star x.val, by simpa only [Metric.mem_closedBall,dist_zero_right,norm_star] using x.2⟩
  invFun x := ⟨star x.val, by simpa only [Metric.mem_closedBall,dist_zero_right,norm_star] using x.2⟩
  left_inv x := Subtype.ext (star_star _)
  right_inv x := Subtype.ext (star_star _)
  continuous_toFun := (by fun_prop : Continuous (fun x : D => star (x.val : ℂ))).subtype_mk (fun x => by simpa only [Metric.mem_closedBall,dist_zero_right,norm_star] using x.2)
  continuous_invFun := (by fun_prop : Continuous (fun x : D => star (x.val : ℂ))).subtype_mk (fun x => by simpa only [Metric.mem_closedBall,dist_zero_right,norm_star] using x.2)

private theorem reflect_z (t : ℝ) : reflect (z t) = z (-t) := by
  apply Subtype.ext
  change star (Real.fourierChar t : ℂ) = (Real.fourierChar (-t) : ℂ)
  rw [AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
  rfl

private def holes (n : ℕ) (x y : D) :=
  ∃ q : Fin n, ∃ t : unitInterval, x = z (-(3*q+t)/(3*n)) ∧
    y = z (-(3*q+3-(t:ℝ))/(3*n))

theorem canonical (n : ℕ) (w : List (ℕ × Bool)) (h : spelling n w) :
    Nonempty (Quot (rel z w) ≃ₜ Quot (holes n)) := by
  obtain ⟨f⟩ := comparison z n w h
  refine ⟨f.trans (Homeomorph.Quot.congr reflect ?_)⟩
  intro x y
  constructor
  · rintro ⟨q,t,rfl,rfl⟩
    exact ⟨q,t,by rw [reflect_z,neg_div],by rw [reflect_z,neg_div]⟩
  · rintro ⟨q,t,hx,hy⟩
    refine ⟨q,t,reflect.injective ?_,reflect.injective ?_⟩
    · rwa [reflect_z,← neg_div]
    · rwa [reflect_z,← neg_div]

end CanonicalHoleBlocks

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
/-- Classify a boundary polygon containing an equally oriented edge pair. -/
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
    (∃ i : Fin w.length, ∀ j : Fin w.length, (w.get j).1 = (w.get i).1 → j = i) →
    (∃ i j : Fin w.length, i ≠ j ∧ (w.get i).1 = (w.get j).1) →
    (∃ i j : Fin w.length, i ≠ j ∧ w.get i = w.get j) →
    Nonempty (Q w ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    ∃ (o : Bool) (p n : ℕ), (1 ≤ p ∨ o = true ∧ 1 ≤ n) ∧ Nonempty (Q w ≃ₜ Quot (R o p n))
/-- Classify the remaining boundary words with all glued pairs oppositely oriented. -/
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
  ∀ w : List (ℕ × Bool), w ≠ [] → (∀ e, (w.filter (fun s => s.1 == e)).length ≤ 2) →
    (∀ (l r : List (ℕ × Bool)) (e : ℕ) (b : Bool), w ≠ l ++ (e,b) :: (e,!b) :: r) →
    (∃ i : Fin w.length, ∀ j : Fin w.length, (w.get j).1 = (w.get i).1 → j = i) →
    (∃ i j : Fin w.length, i ≠ j ∧ (w.get i).1 = (w.get j).1) →
    (∀ i j : Fin w.length, i ≠ j → w.get i ≠ w.get j) →
    ¬ (∃ n : ℕ, w.length = 3*n ∧ ∀ i j : Fin w.length, i ≠ j →
      ((w.get i).1 = (w.get j).1 ↔ i.val/3=j.val/3 ∧ i.val%3 ≠ 1 ∧ j.val%3 ≠ 1) ∧
      ((w.get i).1 = (w.get j).1 → (w.get i).2 ≠ (w.get j).2)) →
    Nonempty (Q w ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    ∃ (o : Bool) (p n : ℕ), (1 ≤ p ∨ o = true ∧ 1 ≤ n) ∧ Nonempty (Q w ≃ₜ Quot (R o p n))

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro twisted other w hw cap reduced free glued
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
  by_cases hn : ∃ n, CanonicalHoleBlocks.spelling n w
  · obtain ⟨n,hn⟩ := hn
    have len := hn.1
    have hpos := List.length_pos_iff.mpr hw
    have pos : 1 ≤ n := by omega
    obtain ⟨f⟩ := CanonicalHoleBlocks.canonical n w hn
    have hr (x y : D) : CanonicalHoleBlocks.holes n x y ↔ R true 0 n x y := by
      constructor
      · rintro ⟨q,t,h⟩
        exact Or.inr ⟨q,t,by simpa [R,CanonicalHoleBlocks.z,z] using h⟩
      · rintro (⟨i,_⟩|⟨q,t,h⟩)
        · exact Fin.elim0 i
        · exact ⟨q,t,by simpa [R,CanonicalHoleBlocks.z,z] using h⟩
    exact Or.inr ⟨true,0,n,Or.inr ⟨rfl,pos⟩,⟨f.trans (Homeomorph.Quot.congrRight hr)⟩⟩
  · by_cases he : ∃ i j : Fin w.length, i ≠ j ∧ w.get i = w.get j
    · exact twisted w hw cap reduced free glued he
    · push Not at he
      exact other w hw cap reduced free glued he hn

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
