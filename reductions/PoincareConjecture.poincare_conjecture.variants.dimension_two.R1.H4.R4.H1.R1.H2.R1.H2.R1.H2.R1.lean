import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Folding a proper inverse pair

Put the two adjacent edges on the radial sides of a triangle. After these sides are
identified, the remaining perimeter parametrizes a unit disk in the order in which
the surviving sides occur.
-/
open Set
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H2_R1

/-- The triangular disk with its two radial sides matched is a disk whose base traces its circle. -/
def H1 : Prop :=
  let I := Icc (0 : ℝ) 1
  let T := {x : I × I // x.2 ≤ x.1}
  let S (x y : T) := (x.1.1 : ℝ) = y.1.1 ∧ (x.1.2 : ℝ) = 0 ∧ (y.1.2 : ℝ) = y.1.1
  let base (t : I) := Quot.mk S (⟨(1,t),t.2.2⟩ : T)
  let D := Metric.closedBall (0 : ℂ) 1
  ∃ h : Quot S ≃ₜ D, ∀ t : I, (h (base t)).val = (Real.fourierChar t : ℂ)

/-- Straighten the inverse edges to the radial sides and place the surviving sides on the base. -/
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
  ∀ (l r : List (ℕ × Bool)) (e : ℕ) (b : Bool),
    let w := l ++ (e,b) :: (e,!b) :: r
    (l ≠ [] ∨ r ≠ []) → (∀ a, (w.filter (fun s => s.1 == a)).length ≤ 2) →
    ∃ v : List (ℕ × Bool), v.length < w.length ∧ v ≠ [] ∧
      (∀ a, (v.filter (fun s => s.1 == a)).length ≤ 2) ∧
      Nonempty (Quot (R z w) ≃ₜ Quot (R g v))

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1.H2 := by
  intro hfold hcut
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
  obtain ⟨h, hm⟩ := hfold
  have mark (t : ℝ) (ht : t ∈ I) : h (g t) = z t := by
    apply Subtype.ext
    change (h (base (projIcc 0 1 zero_le_one t))).val = (Real.fourierChar t : ℂ)
    rw [projIcc_of_mem zero_le_one ht]
    exact hm (⟨t,ht⟩ : I)
  intro l r e b w hrest hcap
  obtain ⟨v,hlt,hv,hcv,⟨E⟩⟩ := hcut l r e b hrest hcap
  refine ⟨v,hlt,hv,hcv,⟨E.trans (Homeomorph.Quot.congr h ?_)⟩⟩
  change ∀ x y, R g v x y ↔ R z v (h x) (h y)
  have bounded (i : Fin v.length) (t : ℝ) (ht : t ∈ I) : ((i:ℝ)+t)/v.length ∈ I := by
    have hi : (i:ℝ)+1 ≤ v.length := by exact_mod_cast i.isLt
    have hpos : (0:ℝ) < v.length := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) i.isLt
    exact ⟨div_nonneg (by positivity [ht.1]) hpos.le,(div_le_one hpos).mpr (by linarith [ht.2])⟩
  have flip (i j : Fin v.length) (t : I) :
      (if (v.get i).2 = (v.get j).2 then (t:ℝ) else 1-t) ∈ I := by
    split
    · exact t.2
    · exact ⟨sub_nonneg.mpr t.2.2,sub_le_self _ t.2.1⟩
  intro x y
  constructor
  · rintro ⟨i,j,hd,hn,t,rfl,rfl⟩
    exact ⟨i,j,hd,hn,t,mark _ (bounded i t t.2),mark _ (bounded j _ (flip i j t))⟩
  · rintro ⟨i,j,hd,hn,t,hx,hy⟩
    exact ⟨i,j,hd,hn,t,h.injective (hx.trans (mark _ (bounded i t t.2)).symm),
      h.injective (hy.trans (mark _ (bounded j _ (flip i j t))).symm)⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H2_R1
