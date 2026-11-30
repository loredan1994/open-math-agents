import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

namespace PrimeGap378233

/-- A symbolic cutoff for the counting argument; its expanded numeral is
unnecessary. -/
def cutoffAt (E : ℕ) : ℕ := (4^E)^2

def explicitCutoff : ℕ := cutoffAt (2^50)

/-- Split Chebyshev's elementary upper bound into two summands, each at most
q/E once the square root of q is at least 4^E. -/
theorem sparse_above_power {E q : ℕ} (e2 : 2 ≤ E) (high : cutoffAt E ≤ q) :
    E * q.primeCounting ≤ 2*q ∧ E^2 ≤ q := by
  unfold cutoffAt at high
  have ep : E ≤ 4^E := (Nat.lt_two_pow_self (n := E)).le.trans
    (Nat.pow_le_pow_left (by decide : 2 ≤ 4) E)
  have eqcap : E^2 ≤ q := (Nat.pow_le_pow_left ep 2).trans high
  have qbig : (1 : ℝ) < q := by
    have e4 : 2^2 ≤ E^2 := Nat.pow_le_pow_left e2 2
    exact_mod_cast (show 1 < q by omega)
  have epos : (0 : ℝ) < E := by exact_mod_cast (show 0 < E by omega)
  have qpos : (0 : ℝ) < q := by linarith
  have pc : (0 : ℝ) < 4^E := by positivity
  have rle : (4 : ℝ)^E ≤ Real.sqrt q := by
    apply (Real.le_sqrt pc.le qpos.le).2
    exact_mod_cast high
  have eroot : (E : ℝ) ≤ Real.sqrt q := le_trans (by exact_mod_cast ep) rle
  have root1 : (1 : ℝ) < Real.sqrt q := lt_of_lt_of_le (by exact_mod_cast (show 1<E by omega)) eroot
  have rl := Real.log_pos root1
  have logs := Real.log_le_log pc rle
  rw [Real.log_pow] at logs
  have first : (E : ℝ)*(Real.log 4*q / Real.log (Real.sqrt q)) ≤ q := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ rl).2
    calc
      (E : ℝ)*(Real.log 4*q) = q*((E : ℝ)*Real.log 4) := by ring
      _ ≤ q*Real.log (Real.sqrt q) := mul_le_mul_of_nonneg_left logs qpos.le
  have second : (E : ℝ)*Real.sqrt q ≤ q := calc
    _ ≤ Real.sqrt q * Real.sqrt q := mul_le_mul_of_nonneg_right eroot (Real.sqrt_nonneg _)
    _ = q := Real.mul_self_sqrt qpos.le
  have approx := Chebyshev.pi_le_log4_mul_div qbig
  rw [Nat.floor_natCast] at approx
  have sum := mul_le_mul_of_nonneg_left approx epos.le
  rw [mul_add] at sum
  exact ⟨by exact_mod_cast (show (E:ℝ)*q.primeCounting ≤ 2*(q:ℝ) by linarith),eqcap⟩

theorem explicit_cutoff_large {q : ℕ} (high : explicitCutoff ≤ q) : 65536^6 ≤ q := by
  obtain ⟨_,sq⟩ := sparse_above_power (q:=q) (E:=2^50) (by decide) high
  exact (by decide : 65536^6 ≤ (2^50)^2).trans sq

theorem explicit_count_contradiction {q : ℕ} (high : explicitCutoff ≤ q) :
    3^5*(256*q.primeCounting+2) < (q-1)/(256*256) := by
  obtain ⟨density,big⟩ := sparse_above_power (q:=q) (E:=2^50) (by decide) high
  norm_num at density big ⊢
  omega

end PrimeGap378233
#print axioms PrimeGap378233.explicit_count_contradiction
#print axioms PrimeGap378233.explicit_cutoff_large
