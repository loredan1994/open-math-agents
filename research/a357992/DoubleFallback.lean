import JointBirth

namespace Lag357992
open OMA.S_oeis_a357992
variable {a : ℕ → ℕ}

theorem double_fallback_birth (h : IsSeq a) {n p : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬ p ∣ a j) (div : p ∣ a (n+3))
    (fallback₁ : newPrimes (a (n+1)) (a (n+2)) = ∅)
    (fallback₂ : newPrimes (a (n+2)) (a (n+3)) = ∅) : a (n+5) = p := by
  have eq := double_fallback_selector_eq h hp fresh div fallback₁ fallback₂
  have dv := (sel_spec h (n+1)).2.2.2.1
  rw [eq] at dv
  exact birth_after_carried_selector h hp fresh div dv
    (fun adj => (joint_second_form h hp fresh div adj).2.1 eq.symm)

/-- Two consecutive carriers of a freshly introduced prime force the next
selector to be a new prime absent from the first selector. -/
theorem joint_new_selector (h : IsSeq a) {n p : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬ p ∣ a j) (div : p ∣ a (n+3)) (adj : p ∣ a (n+4)) :
    (sel a h (n+1)).Prime ∧ ¬ sel a h (n+1) ∣ sel a h n := by
  have leg := (sel_spec h (n+1)).2.2.2.2
  have first := (sel_spec h n).2.2.2.2
  have ne := (joint_second_form h hp fresh div adj).2.1
  have born := first_factor_form h hp fresh div
  rcases leg with mem|⟨fallback₂,eq⟩
  · obtain ⟨m,miss⟩ := Finset.mem_filter.mp mem
    exact ⟨Nat.prime_of_mem_primeFactors m,fun d => miss (d.trans (sel_spec h n).2.2.2.1)⟩
  · exfalso
    rcases first with mem|⟨fallback₁,_⟩
    · have pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp mem).1
      have dvd : sel a h (n+1) ∣ sel a h n := by
        rw [eq]
        apply Finset.prod_primes_dvd
        · intro q qm
          exact (Nat.prime_of_mem_primeFactors qm).prime
        · intro q qm
          have pp := Nat.prime_of_mem_primeFactors qm
          have d : q ∣ a (n+3) := by
            by_contra miss
            have m : q ∈ newPrimes (a (n+2)) (a (n+3)) :=
              Finset.mem_filter.mpr ⟨qm,miss⟩
            exact Finset.notMem_empty _ (fallback₂ ▸ m)
          rw [born] at d
          rcases pp.dvd_mul.mp d with ds|dp
          · exact ds
          · obtain rfl := (Nat.prime_dvd_prime_iff_eq pp hp).mp dp
            exact False.elim (fresh _ (by omega) (Nat.dvd_of_mem_primeFactors qm))
      have hs := (sel_spec h (n+1)).1
      exact ne (((Nat.dvd_prime pr).mp dvd).resolve_left (by omega)).symm
    · exact ne (double_fallback_selector_eq h hp fresh div fallback₁ fallback₂).symm

end Lag357992
#print axioms Lag357992.joint_new_selector
#print axioms Lag357992.double_fallback_birth
