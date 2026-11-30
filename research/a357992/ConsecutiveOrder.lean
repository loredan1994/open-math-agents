import Permutation
import Mathlib.NumberTheory.Bertrand

namespace Lag357992
open OMA.S_oeis_a357992

/-- Bertrand's postulate gives a strict doubling bound for consecutive
primes, including the pair (2,3). -/
theorem consecutive_prime_bound {p q : ℕ} (hp : p.Prime) (_hq : q.Prime) (_pq : p<q)
    (gap : ∀ r, r.Prime → p<r → r<q → False) : q < 2*p := by
  obtain ⟨r,hr,pr,le⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have qr : q ≤ r := le_of_not_gt (gap r hr pr)
  have ne : r ≠ 2*p := by
    intro e
    have dv : 2 ∣ r := e ▸ dvd_mul_right _ _
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp dv
    have lower := hp.two_le
    omega
  exact lt_of_le_of_lt qr (lt_of_le_of_ne le ne)

/-- An ordering statement for consecutive prime values extends to all prime
values when the intermediate primes all occur as terms. -/
theorem prime_order_of_consecutive_of_hits {a : ℕ → ℕ}
    (hits : ∀ p, p.Prime → ∃ i, a i=p)
    (localOrder : ∀ {p q i j : ℕ}, p.Prime → q.Prime → p<q →
      (∀ r, r.Prime → p<r → r<q → False) → a i=p → a j=q → i<j) :
    ∀ i j, (a i).Prime → (a j).Prime → a i<a j → i<j := by
  have chain (d : ℕ) : ∀ {p q i j : ℕ}, q-p=d → p.Prime → q.Prime →
      p<q → a i=p → a j=q → i<j := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro p q i j dist hp hq pq ei ej
      by_cases between : ∃ r, r.Prime ∧ p<r ∧ r<q
      · obtain ⟨r,hr,pr,rq⟩ := between
        obtain ⟨k,ek⟩ := hits r hr
        have ik : i<k := ih (r-p) (by omega) rfl hp hr pr ei ek
        have kj : k<j := ih (q-r) (by omega) rfl hr hq rq ek ej
        exact ik.trans kj
      · exact localOrder hp hq pq (fun r hr pr rq => between ⟨r,hr,pr,rq⟩) ei ej
  intro i j hi hj lt
  exact chain (a j-a i) rfl hi hj lt rfl rfl

theorem prime_order_of_consecutive {a : ℕ → ℕ} (h : IsSeq a)
    (localOrder : ∀ {p q i j : ℕ}, p.Prime → q.Prime → p<q →
      (∀ r, r.Prime → p<r → r<q → False) → a i=p → a j=q → i<j) :
    ∀ i j, (a i).Prime → (a j).Prime → a i<a j → i<j :=
  prime_order_of_consecutive_of_hits
    (fun p hp => ((permutation h).2 p).mpr hp.pos) localOrder

end Lag357992
#print axioms Lag357992.consecutive_prime_bound
#print axioms Lag357992.prime_order_of_consecutive_of_hits
#print axioms Lag357992.prime_order_of_consecutive
