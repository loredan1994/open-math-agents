import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Rotate the inverse pair to the beginning of the polygon

Moving the prefix past the inverse pair also moves it behind the suffix. The
rotation preserves edge multiplicity and reduces straightening to a pair at the origin.
-/
open Set
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- A one-side rotation of the signed perimeter induces a homeomorphism of its quotient. -/
def H1 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let R {X : Type} (q : ℝ → X) (w : List (ℕ × Bool)) (x y : X) :=
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, x = q ((i+t)/w.length) ∧
      y = q ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length)
  ∀ (a : ℕ × Bool) (w : List (ℕ × Bool)), Nonempty (Quot (R z (a::w)) ≃ₜ Quot (R z (w++[a])))

/-- Straighten an inverse pair displayed at the beginning of the perimeter. -/
def H2 : Prop :=
  let I := Icc (0 : ℝ) 1
  let T := {x : I × I // x.2 ≤ x.1}
  let S (x y : T) := (x.1.1 : ℝ) = y.1.1 ∧ (x.1.2 : ℝ) = 0 ∧ (y.1.2 : ℝ) = y.1.1
  let base (t : I) := Quot.mk S (⟨(1,t),t.2.2⟩ : T)
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let g (t : ℝ) := base (projIcc 0 1 zero_le_one t)
  let R {X : Type} (q : ℝ → X) (w : List (ℕ × Bool)) (x y : X) :=
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, x = q ((i+t)/w.length) ∧
      y = q ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length)
  ∀ (s : List (ℕ × Bool)) (e : ℕ) (b : Bool),
    let w := (e,b) :: (e,!b) :: s
    s ≠ [] → (∀ a, (w.filter (fun s => s.1 == a)).length ≤ 2) →
    ∃ v : List (ℕ × Bool), v.length < w.length ∧ v ≠ [] ∧
      (∀ a, (v.filter (fun k => k.1 == a)).length ≤ 2) ∧
      Nonempty (Quot (R z w) ≃ₜ Quot (R g v))

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro rot cut
  let I := Icc (0 : ℝ) 1
  let T := {x : I × I // x.2 ≤ x.1}
  let S (x y : T) := (x.1.1 : ℝ) = y.1.1 ∧ (x.1.2 : ℝ) = 0 ∧ (y.1.2 : ℝ) = y.1.1
  let base (t : I) := Quot.mk S (⟨(1,t),t.2.2⟩ : T)
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let g (t : ℝ) := base (projIcc 0 1 zero_le_one t)
  let R {X : Type} (q : ℝ → X) (w : List (ℕ × Bool)) (x y : X) :=
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, x = q ((i+t)/w.length) ∧
      y = q ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length)
  let Q (w : List (ℕ × Bool)) := Quot (R z w)
  have move (l r : List (ℕ × Bool)) : Nonempty (Q (l++r) ≃ₜ Q (r++l)) := by
    induction l generalizing r with
    | nil => rw [List.nil_append,List.append_nil]; exact ⟨Homeomorph.refl _⟩
    | cons a l ih =>
      obtain ⟨f⟩ := rot a (l++r)
      obtain ⟨k⟩ := ih (r++[a])
      rw [List.append_assoc] at f
      rw [List.append_assoc,List.singleton_append] at k
      exact ⟨f.trans k⟩
  intro l r e b w hrest hcap
  let s := r++l
  let u := (e,b)::(e,!b)::s
  have hs : s ≠ [] := by
    intro h
    obtain ⟨hr,hl⟩ := List.append_eq_nil_iff.mp h
    exact hrest.elim (fun f => f hl) (fun f => f hr)
  have hcu : ∀ a, (u.filter (fun k => k.1 == a)).length ≤ 2 := by
    intro a
    have hp : w.Perm u := by
      simpa [w,u,s] using List.perm_append_comm (l₁ := l) (l₂ := (e,b)::(e,!b)::r)
    simpa only [(hp.filter _).length_eq] using hcap a
  obtain ⟨v,hlt,hv,hcv,⟨E⟩⟩ := cut s e b hs hcu
  have hl : u.length = w.length := by simp [u,w,s]; omega
  obtain ⟨f⟩ := move l ((e,b)::(e,!b)::r)
  exact ⟨v,hl ▸ hlt,hv,hcv,⟨f.trans E⟩⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
