import Hold
import PrimeSparsity
import FrontierCount

/-! On the prime terms of A378233, proposed by David James Sycamore and
Michael De Vlieger, with Lean statement by Sudharsan Rajendiran. -/
namespace PrimeGap378233
open OMA.S_oeis_a378233

theorem release_at {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (large : 65536^6 ≤ q) (pq : p < q) (neighbors : ∀ s, s.Prime → s < q → s ≤ p)
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j) (hit : q ∣ a (k+3))
    (sparse : 3^5*(256*q.primeCounting+2) < (q-1)/(256*256)) :
    (∀ i, 0 < i → i ≤ k+3 → a i ≠ p) ∧ a (k+4)=p := by
  have q19 : 19 ≤ q := by omega
  have missing := absent_term_until_successor hp hq large pq neighbors fresh
  refine ⟨missing,missing_predecessor_released hp hq pq neighbors fresh hit missing ?_⟩
  intro old
  obtain ⟨wide,rank⟩ := band_at_birth hp hq large pq neighbors fresh old
  have w : q ≤ 256*pick k := by omega
  have bound := frontier_pick_count hq (output_spec k).1 w (band_mass large w) fresh
  have birth := semiprime_birth_from_nineteen hq q19 fresh hit
  have lower := density_count hq rfl birth fresh (by decide : 1 < 256) wide
  change _ ≤ pickCount k (pick k) at lower
  change (frontierPrimes (pick k) q).card ≤ 5 at rank
  have upper := Nat.mul_le_mul_right (256*q.primeCounting+2)
    (Nat.pow_le_pow_right (by decide : 0 < 3) rank)
  exact (sparse).not_ge ((lower.trans bound).trans upper)

/-- For all sufficiently large consecutive primes p<q, p itself first appears
in the very next term after the first occurrence of q as a factor. -/
theorem eventual_successor_release : ∃ Q : ℕ, 19 ≤ Q ∧ ∀ {p q k : ℕ}, Q ≤ q →
    p.Prime → q.Prime → p < q → (∀ s, s.Prime → s < q → s ≤ p) →
    (∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j) → q ∣ a (k+3) →
    (∀ i, 0 < i → i ≤ k+3 → a i ≠ p) ∧ a (k+4)=p := by
  obtain ⟨T,sparse⟩ := eventually_count_contradiction
  refine ⟨max T (65536^6),by omega,?_⟩
  intro p q k qcap hp hq pq neighbors fresh hit
  have large : 65536^6 ≤ q := by omega
  exact release_at hp hq large pq neighbors fresh hit (sparse q (by omega))

theorem ordered_from_release {B : ℕ} (base : 19 ≤ B)
    (release : ∀ {p q k : ℕ}, B ≤ q →
      p.Prime → q.Prime → p < q → (∀ s, s.Prime → s < q → s ≤ p) →
      (∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j) → q ∣ a (k+3) →
      (∀ i, 0 < i → i ≤ k+3 → a i ≠ p) ∧ a (k+4)=p) :
    ∀ p ≥ B, p.Prime →
      ∃ i, 0 < i ∧ a i=p ∧ ∀ j, 0 < j → (a j).Prime → p < a j → i < j := by
  intro p pb hp
  have nex : ∃ q, p < q ∧ q.Prime := by
    obtain ⟨q,b,hq⟩ := Nat.exists_infinite_primes (p+1)
    exact ⟨q,b,hq⟩
  let q := Nat.find nex
  obtain ⟨pq,hq⟩ := Nat.find_spec nex
  change p < q at pq
  change q.Prime at hq
  have neighbors : ∀ s, s.Prime → s < q → s ≤ p := fun s hs lt =>
    le_of_not_gt (fun gt => Nat.find_min nex lt ⟨gt,hs⟩)
  obtain ⟨t,tp,_,dv⟩ := factor_by_square hq
  have ex : ∃ t, 0 < t ∧ q ∣ a t := ⟨t,tp,dv⟩
  let t := Nat.find ex
  obtain ⟨pos,hit⟩ := Nat.find_spec ex
  change 0 < t at pos
  change q ∣ a t at hit
  have three : 3 ≤ t := by
    by_contra! sm
    have low := Nat.le_of_dvd (all_pos _ pos) hit
    rcases (show t=1 ∨ t=2 by omega) with e|e <;> rw [e] at low <;> simp only [a_one,a_two] at low <;> omega
  obtain ⟨k,ek⟩ : ∃ k,t=k+3 := ⟨t-3,by omega⟩
  have fresh : ∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j := fun j jp b d =>
    Nat.find_min ex (show j < t by omega) ⟨jp,d⟩
  have born : q ∣ a (k+3) := ek ▸ hit
  have eq := (release (by omega : B ≤ q) hp hq pq neighbors fresh born).2
  refine ⟨k+4,by omega,eq,?_⟩
  intro j jp prime larger
  by_contra! early
  by_cases earlier : j ≤ k+2
  · have bound := (before_birth hq jp (fun l lp lb => fresh l lp (by omega))).2 (a j) prime (dvd_refl _)
    rcases eq_or_lt_of_le bound with same|less
    · exact fresh j jp earlier (same ▸ dvd_refl _)
    · exact larger.not_ge (neighbors _ prime less)
  rcases (show j=k+3 ∨ j=k+4 by omega) with j3|j4
  · rw [j3, semiprime_birth_from_nineteen hq (by omega) fresh born] at prime
    have dv : q ∣ pick k*q := dvd_mul_left q _
    have same := (Nat.prime_dvd_prime_iff_eq hq prime).mp dv
    have lt := Nat.mul_lt_mul_of_pos_right (output_spec k).1.one_lt hq.pos
    rw [one_mul] at lt
    omega
  · rw [j4,eq] at larger
    exact larger.false

/-- All sufficiently large primes occur as terms. Each precedes every
occurrence of any larger prime, even when the larger index was not fixed
in advance. The result does not assume the permutation conjecture. -/
theorem eventual_prime_order : ∃ B : ℕ, ∀ p ≥ B, p.Prime →
    ∃ i, 0 < i ∧ a i=p ∧ ∀ j, 0 < j → (a j).Prime → p < a j → i < j := by
  obtain ⟨B,base,release⟩ := eventual_successor_release
  exact ⟨B,ordered_from_release base release⟩

end PrimeGap378233
#print axioms PrimeGap378233.eventual_prime_order
#print axioms PrimeGap378233.eventual_successor_release
