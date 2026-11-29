import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Extract a crosscap from a signed polygon

For a pair of equally oriented sides, the normalizing move gathers the two
copies at the start of the boundary word. The terminal two-sided polygon is
already the nonorientable genus-one canonical quotient: its two half-circles
are glued in the same direction. The comparison below also accounts for the
two possible orders in which the signed word records a pair of sides.
-/
open Set Topology
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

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

private theorem equal_sides (D : Type) [TopologicalSpace D] (z : ℝ → D) (a : ℕ × Bool) :
  let Q (w : List (ℕ × Bool)) := Quot (fun x y : D =>
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, x = z ((i+t)/w.length) ∧
      y = z ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length))
  Nonempty (Q [a,a] ≃ₜ Quot (fun x y : D => ∃ t : Icc (0 : ℝ) 1,
    x = z (t/2) ∧ y = z ((1+(t:ℝ))/2))) := by
  let r (x y : D) := ∃ t : Icc (0 : ℝ) 1, x = z (t/2) ∧ y = z ((1+(t:ℝ))/2)
  obtain ⟨h⟩ := symmetricQuot r
  refine ⟨(Homeomorph.Quot.congrRight (r' := fun x y => r x y ∨ r y x) ?_).trans h⟩
  intro x y
  constructor
  · rintro ⟨i,j,hn,_,t,hx,hy⟩
    fin_cases i <;> fin_cases j <;> simp_all [r] <;> aesop
  · rintro (⟨t,hx,hy⟩ | ⟨t,hy,hx⟩)
    · exact ⟨0,1,(show (0 : Fin 2) ≠ 1 by decide),rfl,t,by simpa using hx,by simpa using hy⟩
    · exact ⟨1,0,(show (1 : Fin 2) ≠ 0 by decide),rfl,t,by simpa using hx,by simpa using hy⟩

/-- Gather a repeated side with matching signs to the front of a longer word. -/
def H1 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let Q (w : List (ℕ × Bool)) := Quot (fun a b : D =>
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, a = z ((i+t)/w.length) ∧
      b = z ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length))
  ∀ w : List (ℕ × Bool), w ≠ [] → (∀ e, (w.filter (fun s => s.1 == e)).length ≤ 2) →
    (∀ (l r : List (ℕ × Bool)) (e : ℕ) (b : Bool), w ≠ l ++ (e,b) :: (e,!b) :: r) →
    (∃ i j : Fin w.length, i ≠ j ∧ w.get i = w.get j) →
    3 ≤ w.length →
    ∃ (a : ℕ × Bool) (s : List (ℕ × Bool)), s ≠ [] ∧
      (∀ e, ((a :: a :: s).filter (fun k => k.1 == e)).length ≤ 2) ∧
      Nonempty (Q w ≃ₜ Q (a :: a :: s))

/-- Classify a single crosscap block followed by at least one more side. -/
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
    Nonempty (Q (a :: a :: s) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    ∃ (o : Bool) (p n : ℕ), (1 ≤ p ∨ o = true ∧ 1 ≤ n) ∧ Nonempty (Q (a :: a :: s) ≃ₜ Quot (R o p n))

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro gather classify w hw cap reduced pair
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
  by_cases long : 3 ≤ w.length
  · obtain ⟨a,s,hs,hcap,⟨e⟩⟩ := gather w hw cap reduced pair long
    rcases classify a s hs hcap with hf | ⟨o,p,n,par,⟨f⟩⟩
    · obtain ⟨f⟩ := hf
      exact Or.inl ⟨e.trans f⟩
    · exact Or.inr ⟨o,p,n,par,⟨e.trans f⟩⟩
  · obtain ⟨i,j,hn,he⟩ := pair
    cases w with
    | nil => exact (hw rfl).elim
    | cons a tail =>
      cases tail with
      | nil => fin_cases i <;> fin_cases j <;> contradiction
      | cons b s =>
        have hs : s = [] := by
          apply List.length_eq_zero_iff.mp
          change ¬ 3 ≤ s.length + 1 + 1 at long
          omega
        subst s
        have hab : a = b := by fin_cases i <;> fin_cases j <;> simp_all
        subst b
        let r (x y : D) := ∃ t : Icc (0 : ℝ) 1, x = z (t/2) ∧ y = z ((1+(t:ℝ))/2)
        have rel (u v : D) : R false 1 0 u v ↔ r u v := by
          constructor
          · rintro (⟨k,t,hk⟩ | ⟨k,_⟩)
            · fin_cases k; exact ⟨t,by simpa [R] using hk⟩
            · exact Fin.elim0 k
          · rintro ⟨t,ht⟩
            exact Or.inl ⟨0,t,by simpa [R] using ht⟩
        obtain ⟨e⟩ := equal_sides D z a
        exact Or.inr ⟨false,1,0,Or.inl (by decide),⟨e.trans (Homeomorph.Quot.congrRight rel).symm⟩⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
