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

/-- The residue of the unreduced integer numerator at index 2n, for
every order n=16k, depends only on the zero digits of k−1. -/
theorem numerator_mod_eight {n k : ℕ} {S : ℕ → ℚ} (hk : 2 ≤ k) (order : n=16*k)
    (init : ∀ i, i < n → S i=1)
    (rec : ∀ m, n ≤ m → S m=(∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n)) :
    ∃ A : ℤ, S (2*n)*(8*(k:ℚ))=(A:ℚ) ∧
      (A:ZMod 8)=4*(ParityZeros.zeroDigits (k-1):ZMod 8) := by
  obtain ⟨u,G,T,u0,u1,u2,low,g0,upper,correction,eq,hT⟩ :=
    ModEightRational.rational_block (by omega) order init rec
  rw [ParityCriterion.half_sum hk u G u0 u1 u2 low g0 upper correction,
    ParityZeros.coefficient k hk] at hT
  let z : ℤ := ParityZeros.zeroDigits (k-1)
  have hd : (4:ℤ) ∣ T-2*z := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
    push_cast
    simpa [z] using sub_eq_zero.mpr hT
  obtain ⟨v,hv⟩ := hd
  refine ⟨8*(k:ℤ)+2*T,by simpa using eq,?_⟩
  have h : 8*(k:ℤ)+2*T=4*z+8*((k:ℤ)+v) := by omega
  rw [h]
  simp [z,show (8:ZMod 8)=0 by decide]

#print axioms numerator_mod_eight
#print axioms first_of_odd_zero_digits
#print axioms first_of_binary_test
#print axioms first_at_twice
end HannaSomos.EvenFamily
