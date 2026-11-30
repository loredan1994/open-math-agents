import ModEightRational
import ParityZeros

/-! For these orders the halved numerator is two modulo four. Since the
half-order is a multiple of eight, cancellation cannot make the term integral. -/
namespace HannaSomos.EvenFamily

theorem first_at_twice {r n : ℕ} {S : ℕ → ℚ} (order : n=112*2^r)
    (init : ∀ i, i < n → S i=1)
    (rec : ∀ m, n ≤ m → S m=(∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n)) :
    (¬ ∃ z : ℤ, S (2*n)=z) ∧ (∀ i, i < 2*n → ∃ z : ℤ, S i=z) := by
  apply ModEightRational.first_of_half_two (k:=7*2^r) (by positivity) (by rw [order];ring) init rec
  exact ParityCriterion.half_sum_family r

/-- For every k at least two the first denominator can be tested with the
binary expansion of 4k−1. Here ones counts its non-leading ones. -/
theorem first_of_binary_test {n k : ℕ} {S : ℕ → ℚ} (hk : 2 ≤ k) (order : n=16*k)
    (test : 1 + ParityAggregate.weight (4*k-1) + 2 +
      2*(ParityDigits.ones (4*k-1) : ZMod 4)=2)
    (init : ∀ i, i < n → S i=1)
    (rec : ∀ m, n ≤ m → S m=(∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n)) :
    (¬ ∃ z : ℤ, S (2*n)=z) ∧ (∀ i, i < 2*n → ∃ z : ℤ, S i=z) := by
  apply ModEightRational.first_of_half_two (by omega) order init rec
  intro u G u0 u1 u2 low g0 upper correction
  exact (ParityCriterion.half_sum hk u G u0 u1 u2 low g0 upper correction).trans test

theorem first_of_odd_zero_digits {n k : ℕ} {S : ℕ → ℚ} (hk : 2 ≤ k) (order : n=16*k)
    (odd : Odd (ParityZeros.zeroDigits (k-1)))
    (init : ∀ i, i < n → S i=1)
    (rec : ∀ m, n ≤ m → S m=(∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n)) :
    (¬ ∃ z : ℤ, S (2*n)=z) ∧ (∀ i, i < 2*n → ∃ z : ℤ, S i=z) := by
  exact ModEightRational.first_of_half_two (by omega) order init rec (ParityZeros.half_sum_odd hk odd)

#print axioms first_of_odd_zero_digits
#print axioms first_of_binary_test
#print axioms first_at_twice
end HannaSomos.EvenFamily
