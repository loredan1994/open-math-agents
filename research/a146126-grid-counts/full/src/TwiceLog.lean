import Residual

namespace GridMarking
open Finset
open scoped Classical
variable {α ι : Type*} [DecidableEq α]

/-- The ordered double sum of conflicts is invariant on interchanging the marked endpoint. -/
theorem swap_conflicts (U : Finset α) (bad : α → α → Prop)
    (symm : ∀ {x y}, bad x y → bad y x) (f : α → α → ℕ) :
    (∑ a ∈ U, ∑ b ∈ U.filter (bad a), f a b) =
     ∑ a ∈ U, ∑ b ∈ U.filter (bad a), f b a := by
  classical
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  simp [show bad b a ↔ bad a b from ⟨symm,symm⟩]

/-- Twice the marked recurrence has a pair term weighted by the entire pair's i-th exponent.
This is the positive-integer form of the recurrence used by the C++ computation. -/
theorem twice_recurrence (U : Finset α) (bad : α → α → Prop)
    (symm : ∀ {x y}, bad x y → bad y x) (refl : ∀ x ∈ U, bad x x)
    (w : α → Exponent ι) (s : Exponent ι) (ht : NoTriple U bad w s) (i : ι) :
    2 * (s i * (fiber U bad w s 0).card) +
      (∑ a ∈ U, ∑ b ∈ U.filter (bad a),
        (w a i+w b i) * (fiber U bad w s (w a+w b)).card) =
      2 * ∑ a ∈ U, w a i * (fiber U bad w s (w a)).card := by
  classical
  let C := fun d => (fiber U bad w s d).card
  have flip : (∑ a ∈ U, ∑ b ∈ U.filter (bad a), w a i * C (w a+w b)) =
      ∑ a ∈ U, ∑ b ∈ U.filter (bad a), w b i * C (w a+w b) := by
    rw [swap_conflicts U bad symm (fun a b => w a i * C (w a+w b))]
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    rw [add_comm (w b) (w a)]
  have recurrence := coefficient_recurrence U bad symm refl w s ht i
  change s i * C 0 + (∑ a ∈ U, w a i * ∑ b ∈ U.filter (bad a), C (w a+w b)) = _ at recurrence
  simp_rw [mul_sum] at recurrence
  change 2 * (s i * C 0) +
      (∑ a ∈ U, ∑ b ∈ U.filter (bad a), (w a i+w b i)*C (w a+w b)) = _
  simp_rw [add_mul,sum_add_distrib]
  rw [←flip]
  omega

#print axioms twice_recurrence
end GridMarking
