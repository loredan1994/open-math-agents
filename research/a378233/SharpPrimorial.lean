import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic

namespace PrimeGap378233

private theorem at_prime {p : ℕ} (hp : p.Prime) :
    primorial p = p * primorial (p-1) := by
  have pp : p-1+1=p := Nat.sub_add_cancel hp.pos
  unfold primorial
  rw [Finset.range_add_one,Finset.filter_insert,if_pos hp,Finset.prod_insert,pp]
  simp

/-- The product of all primes strictly smaller than a prime q exceeds q⁴
from 19 onward. Passing to the next prime at most doubles q by Bertrand,
whereas the primorial gains the preceding prime as a factor. -/
theorem fourth_lt_previous_primorial {q : ℕ} (hq : q.Prime) (large : 19 ≤ q) :
    q^4 < primorial (q-1) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases base : q=19
    · subst q; decide
    have mem : 19 ∈ Nat.primesLE (q-1) :=
      Nat.mem_primesLE.mpr ⟨by omega,by decide⟩
    let S := Nat.primesLE (q-1)
    let p := S.max' ⟨19,mem⟩
    have pin : p ∈ S := S.max'_mem _
    obtain ⟨bound,hp⟩ := Nat.mem_primesLE.mp (show p ∈ Nat.primesLE (q-1) from pin)
    have p19 : 19 ≤ p := S.le_max' _ mem
    have pq : p<q := by omega
    obtain ⟨t,ht,pt,t2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
    have qt : q ≤ t := by
      by_contra! small
      have tm : t ∈ S := Nat.mem_primesLE.mpr ⟨by omega,ht⟩
      exact (Nat.not_le_of_lt pt) (S.le_max' _ tm)
    have prev := ih p pq hp p19
    calc
      q^4 ≤ (2*p)^4 := Nat.pow_le_pow_left (qt.trans t2) _
      _ = 16*p^4 := by ring
      _ ≤ p*p^4 := Nat.mul_le_mul_right _ (by omega)
      _ < p * primorial (p-1) := Nat.mul_lt_mul_of_pos_left prev hp.pos
      _ = primorial p := (at_prime hp).symm
      _ ≤ primorial (q-1) := primorial_mono bound

theorem missing_prime_below_fourth_from_nineteen {q x : ℕ} (hq : q.Prime)
    (large : 19 ≤ q) (pos : 0 < x) (size : x ≤ q^4) :
    ∃ p < q, p.Prime ∧ ¬ p ∣ x := by
  by_contra! all
  have divides : primorial (q-1) ∣ x := by
    rw [primorial_eq_prod_primesLE]
    apply Finset.prod_primes_dvd
    · intro p pm
      exact (Nat.prime_of_mem_primesLE pm).prime
    · intro p pm
      obtain ⟨le,hp⟩ := Nat.mem_primesLE.mp pm
      exact all p (by omega) hp
  exact (Nat.not_le_of_lt (fourth_lt_previous_primorial hq large))
    ((Nat.le_of_dvd pos divides).trans size)

end PrimeGap378233
#print axioms PrimeGap378233.fourth_lt_previous_primorial
#print axioms PrimeGap378233.missing_prime_below_fourth_from_nineteen
