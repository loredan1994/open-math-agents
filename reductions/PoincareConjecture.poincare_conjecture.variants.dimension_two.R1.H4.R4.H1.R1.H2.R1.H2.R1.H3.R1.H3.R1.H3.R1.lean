import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

open Set
namespace CanonicalHandleBlocks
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


/-- Four successive sides give a handle when the two labels recur with opposite
orientation, and neither label appears in any other block. -/
private def spelling (p : ℕ) (w : List (ℕ × Bool)) : Prop :=
  w.length = 4*p ∧ ∀ i j : Fin w.length, i ≠ j →
    ((w.get i).1 = (w.get j).1 ↔ (i.val / 4 = j.val / 4 ∧ i.val % 2 = j.val % 2)) ∧
    ((w.get i).1 = (w.get j).1 → (w.get i).2 ≠ (w.get j).2)

private def oriented {D : Type} (z : ℝ → D) (p : ℕ) (x y : D) :=
  ∃ q : Fin p, ∃ t : unitInterval,
    (x = z ((4*q+t)/(4*p)) ∧ y = z ((4*q+3-(t:ℝ))/(4*p))) ∨
    (x = z ((4*q+1+t)/(4*p)) ∧ y = z ((4*q+4-(t:ℝ))/(4*p)))

private theorem four_positions (i j : ℕ) (hne : i ≠ j)
    (hdiv : i/4 = j/4) (hmod : i%2 = j%2) :
    let q := i/4
    (i=4*q ∧ j=4*q+2) ∨ (i=4*q+1 ∧ j=4*q+3) ∨
    (j=4*q ∧ i=4*q+2) ∨ (j=4*q+1 ∧ i=4*q+3) := by
  dsimp
  omega

theorem comparison {D : Type} [TopologicalSpace D] (z : ℝ → D) (p : ℕ)
    (w : List (ℕ × Bool)) (h : spelling p w) :
    Nonempty (Quot (rel z w) ≃ₜ Quot (oriented z p)) := by
  obtain ⟨hlen,cert⟩ := h
  have denom : (w.length : ℝ) = 4 * (p:ℝ) := by exact_mod_cast hlen
  obtain ⟨e⟩ := symmetricQuot (oriented z p)
  refine ⟨(Homeomorph.Quot.congrRight (r' := fun x y => oriented z p x y ∨ oriented z p y x) ?_).trans e⟩
  intro x y
  constructor
  · rintro ⟨i,j,hij,he,t,rfl,rfl⟩
    have cp := cert i j hij
    rw [if_neg (cp.2 he)]
    obtain ⟨hd,hm⟩ := cp.1.mp he
    let q : Fin p := ⟨i.val/4,by have hi := i.isLt; omega⟩
    have four := four_positions i.val j.val (fun h => hij (Fin.ext h)) hd hm
    change (_ = 4*q.val ∧ _ = 4*q.val+2) ∨ (_ = 4*q.val+1 ∧ _ = 4*q.val+3) ∨
      (_ = 4*q.val ∧ _ = 4*q.val+2) ∨ (_ = 4*q.val+1 ∧ _ = 4*q.val+3) at four
    rcases four with ⟨hi,hj⟩|⟨hi,hj⟩|⟨hj,hi⟩|⟨hj,hi⟩
    · refine Or.inl ⟨q,t, Or.inl ⟨?_,?_⟩⟩ <;> simp [denom,hi,hj] <;> congr 1 <;> ring
    · refine Or.inl ⟨q,t, Or.inr ⟨?_,?_⟩⟩ <;> simp [denom,hi,hj] <;> congr 1 <;> ring
    · refine Or.inr ⟨q,unitInterval.symm t, Or.inl ⟨?_,?_⟩⟩ <;> simp [denom,hi,hj,unitInterval.symm] <;> congr 1 <;> ring
    · refine Or.inr ⟨q,unitInterval.symm t, Or.inr ⟨?_,?_⟩⟩ <;> simp [denom,hi,hj,unitInterval.symm] <;> congr 1 <;> ring
  · let side (q : Fin p) (k : ℕ) (hk : k < 4) : Fin w.length :=
      ⟨4*q.val+k,by have := q.isLt; omega⟩
    have make (q : Fin p) (k l : ℕ) (hk : k < 4) (hl : l < 4) (ne : k ≠ l)
        (par : k%2 = l%2) (t : unitInterval) :
        rel z w (z ((4*q+k+t)/(4*p))) (z ((4*q+l+(1-(t:ℝ)))/(4*p))) := by
      let i := side q k hk
      let j := side q l hl
      have hij : i ≠ j := by intro h; have := congrArg Fin.val h; dsimp [i,j,side] at this; omega
      have cp := cert i j hij
      have he : (w.get i).1 = (w.get j).1 := cp.1.mpr (by dsimp [i,j,side]; constructor <;> omega)
      refine ⟨i,j,hij,he,t,?_,?_⟩ <;> simp only [if_neg (cp.2 he),denom] <;> simp [i,j,side]
    rintro (⟨q,t,h|h⟩|⟨q,t,h|h⟩) <;> obtain ⟨rfl,rfl⟩ := h
    · convert make q 0 2 (by decide) (by decide) (by decide) (by decide) t using 2 <;> congr 1 <;> push_cast <;> ring
    · convert make q 1 3 (by decide) (by decide) (by decide) (by decide) t using 2 <;> congr 1 <;> push_cast <;> ring
    · convert make q 2 0 (by decide) (by decide) (by decide) (by decide) (unitInterval.symm t) using 2 <;> congr 1 <;> simp [unitInterval.symm] <;> ring
    · convert make q 3 1 (by decide) (by decide) (by decide) (by decide) (unitInterval.symm t) using 2 <;> congr 1 <;> simp [unitInterval.symm] <;> ring

end CanonicalHandleBlocks

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
/-- A handle with at least one edge on the boundary of the surface. -/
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
  ∀ (a b : ℕ) (sa sb : Bool) (s : List (ℕ × Bool)), a ≠ b → s ≠ [] →
    (∀ e, (([(a,sa),(b,sb),(a,!sa),(b,!sb)] ++ s).filter (fun k => k.1 == e)).length ≤ 2) →
    let w := [(a,sa),(b,sb),(a,!sa),(b,!sb)] ++ s
    (∃ i : Fin w.length, ∀ j : Fin w.length, (w.get i).1 = (w.get j).1 → i = j) →
    Nonempty (Q ([(a,sa),(b,sb),(a,!sa),(b,!sb)] ++ s) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    ∃ (o : Bool) (p n : ℕ), (1 ≤ p ∨ o = true ∧ 1 ≤ n) ∧ Nonempty (Q ([(a,sa),(b,sb),(a,!sa),(b,!sb)] ++ s) ≃ₜ Quot (R o p n))
/-- In the closed case it remains to classify the words which are not already an ordered sequence of handles. -/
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
  ∀ (a b : ℕ) (sa sb : Bool) (s : List (ℕ × Bool)), a ≠ b → s ≠ [] →
    (∀ e, (([(a,sa),(b,sb),(a,!sa),(b,!sb)] ++ s).filter (fun k => k.1 == e)).length ≤ 2) →
    let w := [(a,sa),(b,sb),(a,!sa),(b,!sb)] ++ s
    (∀ i : Fin w.length, ∃ j : Fin w.length, i ≠ j ∧ (w.get i).1 = (w.get j).1) →
    ¬ (∃ p : ℕ, w.length = 4*p ∧ ∀ i j : Fin w.length, i ≠ j →
        ((w.get i).1 = (w.get j).1 ↔ (i.val / 4 = j.val / 4 ∧ i.val % 2 = j.val % 2)) ∧
        ((w.get i).1 = (w.get j).1 → (w.get i).2 ≠ (w.get j).2)) →
    Nonempty (Q ([(a,sa),(b,sb),(a,!sa),(b,!sb)] ++ s) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    ∃ (o : Bool) (p n : ℕ), (1 ≤ p ∨ o = true ∧ 1 ≤ n) ∧ Nonempty (Q ([(a,sa),(b,sb),(a,!sa),(b,!sb)] ++ s) ≃ₜ Quot (R o p n))

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro boundary closed a b sa sb s hab hs cap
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
  let w := [(a,sa),(b,sb),(a,!sa),(b,!sb)] ++ s
  by_cases hn : ∃ p, CanonicalHandleBlocks.spelling p w
  · obtain ⟨p,hn⟩ := hn
    have hp := hn.1
    simp [w] at hp
    have pos : 1 ≤ p := by omega
    obtain ⟨f⟩ := CanonicalHandleBlocks.comparison z p w hn
    have hr (x y : D) : CanonicalHandleBlocks.oriented z p x y ↔ R true p 0 x y := by
      constructor
      · rintro ⟨i,t,h⟩
        exact Or.inl ⟨i,t,by simpa [R] using h⟩
      · rintro (⟨i,t,h⟩|⟨i,_⟩)
        · exact ⟨i,t,by simpa [R] using h⟩
        · exact Fin.elim0 i
    exact Or.inr ⟨true,p,0,Or.inl pos,⟨f.trans (Homeomorph.Quot.congrRight hr)⟩⟩
  · by_cases hf : ∃ i : Fin w.length, ∀ j : Fin w.length, (w.get i).1 = (w.get j).1 → i = j
    · exact boundary a b sa sb s hab hs cap hf
    · push Not at hf
      exact closed a b sa sb s hab hs cap (fun i => by
        obtain ⟨j,he,ne⟩ := hf i
        exact ⟨j,ne,he⟩) hn

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
