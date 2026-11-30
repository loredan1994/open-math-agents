import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic

namespace PrimeGap378233

/-- Five primes in disjoint dyadic intervals already have product exceeding
q⁴. The cutoff is chosen for a short uniform estimate. -/
theorem missing_prime_below_of_le_fourth {q x : ℕ}
    (large : 17179869184 ≤ q) (pos : 0 < x) (size : x ≤ q^4) :
    ∃ p < q, p.Prime ∧ ¬ p ∣ x := by
  let k := q / 64
  have klarge : 128^4 ≤ k := by norm_num; dsimp [k]; omega
  have kp : 0 < k := by norm_num at klarge; omega
  have qcap : q ≤ 128*k := by dsimp [k]; omega
  have small : 32*k < q := by dsimp [k]; omega
  obtain ⟨a,ha,la,ua⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  obtain ⟨b,hb,lb,ub⟩ := Nat.exists_prime_lt_and_le_two_mul (2*k) (by omega)
  obtain ⟨c,hc,lc,uc⟩ := Nat.exists_prime_lt_and_le_two_mul (4*k) (by omega)
  obtain ⟨d,hd,ld,ud⟩ := Nat.exists_prime_lt_and_le_two_mul (8*k) (by omega)
  obtain ⟨e,he,le,ue⟩ := Nat.exists_prime_lt_and_le_two_mul (16*k) (by omega)
  let S : Finset ℕ := {a,b,c,d,e}
  have casesS (t : ℕ) : t ∈ S ↔ t=a ∨ t=b ∨ t=c ∨ t=d ∨ t=e := by simp [S]
  by_contra! all
  have divides : S.prod id ∣ x := by
    apply Finset.prod_primes_dvd
    · intro t ht
      rcases (casesS t).mp ht with rfl|rfl|rfl|rfl|rfl
      all_goals first | exact ha.prime | exact hb.prime | exact hc.prime | exact hd.prime | exact he.prime
    · intro t ht
      rcases (casesS t).mp ht with rfl|rfl|rfl|rfl|rfl
      all_goals apply all _ (by omega)
      all_goals assumption
  have Sprod : S.prod id = a*(b*(c*(d*e))) := by
    have anb : a ≠ b := by omega
    have anc : a ≠ c := by omega
    have and' : a ≠ d := by omega
    have ane : a ≠ e := by omega
    have bnc : b ≠ c := by omega
    have bnd : b ≠ d := by omega
    have bne : b ≠ e := by omega
    have cnd : c ≠ d := by omega
    have cne : c ≠ e := by omega
    have dne : d ≠ e := by omega
    simp [S,anb,anc,and',ane,bnc,bnd,bne,cnd,cne,dne]
  have qpow : q^4 ≤ k^5 := calc
    q^4 ≤ (128*k)^4 := Nat.pow_le_pow_left qcap _
    _ = 128^4*k^4 := Nat.mul_pow ..
    _ ≤ k*k^4 := Nat.mul_le_mul_right _ klarge
    _ = k^5 := by ring
  have prod_big : k^5 < S.prod id := by
    rw [Sprod,show k^5 = k*(k*(k*(k*k))) by ring]
    gcongr <;> omega
  exact (Nat.not_le_of_lt prod_big) ((Nat.le_of_dvd pos divides).trans (size.trans qpow))

end PrimeGap378233
#print axioms PrimeGap378233.missing_prime_below_of_le_fourth
