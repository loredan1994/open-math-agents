import Order
import Coverage
namespace Sycamore357994
open OMA.S_oeis_a357994 PrimePermutation.Coverage

theorem factor_bound {B r v : ℕ} (hs : Squarefree r) (rv : r ∣ v)
    (bound : ∀ p, p.Prime → p ∣ v → p ≤ B) : r ≤ primorial B := by
  rw [← Nat.prod_primeFactors_of_squarefree hs]
  apply Nat.le_of_dvd (primorial_pos _)
  apply Finset.prod_primes_dvd
  · intro p h
    exact (Nat.prime_of_mem_primeFactors h).prime
  · intro p h
    have hp := Nat.prime_of_mem_primeFactors h
    have pb := bound p hp ((Nat.dvd_of_mem_primeFactors h).trans rv)
    exact Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩)

theorem unbounded_of_selectors (sel : ℕ → ℕ)
    (spec : ∀ i, 3 ≤ i → 1 < sel i ∧ Squarefree (sel i) ∧ sel i ∣ a i)
    (minimal : ∀ i, 3 ≤ i → ∀ v, 0 < v → sel i ∣ v → v < a i →
      ∃ j, 1 ≤ j ∧ j < i ∧ a j = v)
    (B : ℕ) : ∃ p, B < p ∧ p.Prime ∧ ∃ i, 0 < i ∧ p ∣ a i := by
  by_contra! allsmall
  obtain ⟨q,hq,pq⟩ := Nat.exists_infinite_primes (B+1)
  obtain ⟨N,hN⟩ := eventually_above (a:=a) (fun _ hi _ hj he => positive_inj hi hj he) (primorial B*q)
  let i := max 3 N
  have hi : 3 ≤ i := le_max_left .. 
  obtain ⟨hr,sq,rv⟩ := spec i hi
  have rb : sel i ≤ primorial B := factor_bound sq rv (by
    intro p pp pv
    by_contra! lt
    exact allsmall p lt pp i (by omega) pv)
  have lt : sel i*q < a i := lt_of_le_of_lt (Nat.mul_le_mul_right q rb) (hN i (le_max_right ..))
  obtain ⟨j,hj,_,eq⟩ := minimal i hi _ (Nat.mul_pos (by omega) pq.pos) (dvd_mul_right ..) lt
  exact allsmall q (by omega) pq j hj (eq ▸ dvd_mul_left q _)

theorem primes_appear_of_unbounded
    (unbounded : ∀ B : ℕ, ∃ p, B < p ∧ p.Prime ∧ ∃ i, 0 < i ∧ p ∣ a i)
    {p : ℕ} (hp : p.Prime) : ∃ j, 0 < j ∧ a j=p := by
  by_cases hp2 : p=2
  · exact ⟨2,by decide,hp2 ▸ (by decide +kernel : a 2=2)⟩
  obtain ⟨q,pq,hq,i,hi,div⟩ := unbounded p
  have qbig : 2 < q := lt_of_le_of_lt hp.two_le pq
  have eq : ∃ k, OccursFactor q k :=
    ⟨i,a i,in_history hi (by omega : i ≤ i+2),div⟩
  obtain ⟨_,prior⟩ := factor_first_spec pair_form step_value hq qbig eq
  obtain ⟨k,_,hk⟩ := prior p hp.pos pq
  have eh : ∃ k, OccursFactor p k := ⟨k,hk⟩
  have pos : 2 < p := by have := hp.two_le; omega
  exact ⟨_,by omega,(factor_first_spec pair_form step_value hp pos eh).1⟩
end Sycamore357994
#print axioms Sycamore357994.unbounded_of_selectors
#print axioms Sycamore357994.primes_appear_of_unbounded
