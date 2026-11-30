import Mathlib

namespace PrimePermutation.Coverage

/-- Injectivity on the positive indices makes every bounded set of values
eventually disappear. Values at index zero have no bearing on this fact. -/
theorem eventually_above {a : ℕ → ℕ} (hinj : Set.InjOn a (Set.Ici 1)) (B : ℕ) :
    ∃ N : ℕ, ∀ i ≥ N, B < a i := by
  have avoids (m : ℕ) : ∃ N : ℕ, ∀ i ≥ N, a i ≠ m := by
    by_cases h : ∃ i : ℕ, 1 ≤ i ∧ a i = m
    · obtain ⟨j,hj,rfl⟩ := h
      refine ⟨j+1,fun i hi he => ?_⟩
      have eq := hinj (show i ∈ Set.Ici 1 by change 1 ≤ i; omega) hj he
      omega
    · exact ⟨1,fun i hi he => h ⟨i,hi,he⟩⟩
  induction B with
  | zero =>
    obtain ⟨N,hN⟩ := avoids 0
    exact ⟨N,fun i hi => Nat.pos_of_ne_zero (hN i hi)⟩
  | succ b ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := avoids (b+1)
    refine ⟨max N M,fun i hi => ?_⟩
    have h₁ := hN i (by omega)
    have h₂ := hM i (by omega)
    omega

/-- Once the selected least unused multiple of r exceeds m, every smaller
positive multiple of r has already occurred. Here sel i selects a i. -/
theorem hit_of_large_selection {a sel : ℕ → ℕ} {r m : ℕ}
    (minimal : ∀ i, 3 ≤ i → ∀ k, 0 < k → sel i ∣ k → k < a i →
      ∃ j, 1 ≤ j ∧ j < i ∧ a j = k)
    (hm : 0 < m) (hd : r ∣ m)
    (large : ∃ i, 3 ≤ i ∧ sel i = r ∧ m < a i) :
    ∃ j, 1 ≤ j ∧ a j = m := by
  obtain ⟨i,hi,hr,hb⟩ := large
  obtain ⟨j,hj,_,he⟩ := minimal i hi m hm (hr ▸ hd) hb
  exact ⟨j,hj,he⟩

theorem multiples_of_recurrent_selector {a sel : ℕ → ℕ} {r : ℕ}
    (hinj : Set.InjOn a (Set.Ici 1))
    (minimal : ∀ i, 3 ≤ i → ∀ k, 0 < k → sel i ∣ k → k < a i →
      ∃ j, 1 ≤ j ∧ j < i ∧ a j = k)
    (recurs : ∀ N : ℕ, ∃ i ≥ N, sel i = r)
    {m : ℕ} (hm : 0 < m) (hd : r ∣ m) : ∃ j, 1 ≤ j ∧ a j = m := by
  obtain ⟨N,hN⟩ := eventually_above hinj m
  obtain ⟨i,hi,hr⟩ := recurs (max 3 N)
  exact hit_of_large_selection minimal hm hd ⟨i,by omega,hr,hN i (by omega)⟩

/-- A nontrivial squarefree divisor of a prime power can only be its prime. -/
theorem selector_of_power {p r k : ℕ} (hp : p.Prime) (hr : 1 < r)
    (hs : Squarefree r) (hd : r ∣ p^k) : r = p := by
  have hk : k ≠ 0 := by rintro rfl; simp at hd; omega
  exact ((Nat.dvd_prime hp).mp ((hs.dvd_pow_iff_dvd hk).mp hd)).resolve_left (by omega)

/-- Arbitrarily large *pure* powers suffice to cover every multiple of p. -/
theorem multiples_of_powers {a sel : ℕ → ℕ} {p : ℕ} (hp : p.Prime)
    (selector : ∀ i, 3 ≤ i → 1 < sel i ∧ Squarefree (sel i) ∧ sel i ∣ a i)
    (minimal : ∀ i, 3 ≤ i → ∀ k, 0 < k → sel i ∣ k → k < a i →
      ∃ j, 1 ≤ j ∧ j < i ∧ a j = k)
    (powers : ∀ B : ℕ, ∃ i k : ℕ, 3 ≤ i ∧ B < p^k ∧ a i = p^k)
    {m : ℕ} (hm : 0 < m) (hd : p ∣ m) : ∃ j, 1 ≤ j ∧ a j = m := by
  obtain ⟨i,k,hi,large,he⟩ := powers m
  obtain ⟨hr,hs,d⟩ := selector i hi
  exact hit_of_large_selection minimal hm hd
    ⟨i,hi,selector_of_power hp hr hs (he ▸ d),he ▸ large⟩

/-- Once evens are known and one is the initial value, the remaining
surjectivity question is whether arbitrarily large powers of odd primes occur. -/
theorem surj_of_odd_powers {a sel : ℕ → ℕ} (initial : a 1 = 1)
    (selector : ∀ i, 3 ≤ i → 1 < sel i ∧ Squarefree (sel i) ∧ sel i ∣ a i)
    (minimal : ∀ i, 3 ≤ i → ∀ k, 0 < k → sel i ∣ k → k < a i →
      ∃ j, 1 ≤ j ∧ j < i ∧ a j = k)
    (evens : ∀ m : ℕ, 0 < m → 2 ∣ m → ∃ j, 1 ≤ j ∧ a j = m)
    (oddPowers : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ B : ℕ,
      ∃ i k : ℕ, 3 ≤ i ∧ B < p^k ∧ a i = p^k) :
    Set.SurjOn a (Set.Ici 1) (Set.Ici 1) := by
  intro m hm
  change 1 ≤ m at hm
  by_cases h : m = 1
  · exact ⟨1,by simp,initial.trans h.symm⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
  by_cases h₂ : p = 2
  · exact evens m hm (h₂ ▸ hd)
  · exact multiples_of_powers hp selector minimal (oddPowers p hp h₂) hm hd
end PrimePermutation.Coverage

#print axioms PrimePermutation.Coverage.surj_of_odd_powers
#print axioms PrimePermutation.Coverage.multiples_of_recurrent_selector
