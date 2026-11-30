import Mathlib

namespace Israel372457

/-- A fifth-power version of the S-part estimate with exponent 3/5.
Only the five primes left by the finite-prime reduction are needed. -/
def SPartBound (C : ℕ) : Prop :=
  ∀ k p n : ℕ, p ∈ ([13, 19, 31, 37, 43] : List ℕ) →
    p^n ∣ k^2+k+1 → (p^n)^5 ≤ C * (k^2+k+1)^3

/-- Any integer below the known 7-adic candidate falls outside every competing
prime power when the geometric factor exceeds the constant in the S-part estimate. -/
theorem excludes {C k p n : ℕ} (hC : SPartBound C) (hn : C < 3^n)
    (hk : k < 7^n) (hp : p ∈ ([13,19,31,37,43] : List ℕ)) :
    ¬ p^n ∣ k^2+k+1 := by
  intro dvd
  have lo : 13 ≤ p := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; omega
  have hbase : 3 * 7^6 ≤ p^5 := le_trans (by decide : 3 * 7^6 ≤ 13^5) (Nat.pow_le_pow_left lo 5)
  have hpow := Nat.pow_le_pow_left hbase n
  rw [mul_pow, ← pow_mul 7, Nat.mul_comm 6 n, pow_mul 7, ← pow_mul p, Nat.mul_comm 5 n, pow_mul p] at hpow
  have hs : k^2+k+1 ≤ (7^n)^2 := by
    calc
      _ ≤ (k+1)^2 := by nlinarith
      _ ≤ _ := Nat.pow_le_pow_left hk 2
  have hu := Nat.pow_le_pow_left hs 3
  rw [← pow_mul] at hu
  have := calc
    3^n * (7^n)^6 ≤ (p^n)^5 := hpow
    _ ≤ C * (k^2+k+1)^3 := hC k p n hp dvd
    _ ≤ C * (7^n)^6 := Nat.mul_le_mul_left C hu
  have hpos : 0 < (7^n : ℕ)^6 := by positivity
  exact (Nat.not_lt_of_ge this) (Nat.mul_lt_mul_of_pos_right hn hpos)

end Israel372457
#print axioms Israel372457.excludes
