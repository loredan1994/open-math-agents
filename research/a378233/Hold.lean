import FrontierBand
namespace PrimeGap378233
open OMA.S_oeis_a378233

theorem absent_term_until_successor {q p k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (large : 65536^6 ≤ q) (pq : p < q)
    (neighbors : ∀ s, s.Prime → s < q → s ≤ p)
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j) :
    ∀ i, 0 < i → i ≤ k+3 → a i ≠ p := by
  have q2 : q ≤ 2*p := by
    obtain ⟨s,sp,ps,sb⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
    by_contra! hi
    exact ps.not_ge (neighbors _ sp (by omega))
  have massive := band_mass (d:=p) large (by omega)
  intro i pos b eq
  by_cases small : i ≤ 2
  · have val : a i ≤ 2 := by
      rcases (show i=1 ∨ i=2 by omega) with rfl|rfl <;> simp
    omega
  obtain ⟨n,rfl⟩ : ∃ n,i=n+3 := ⟨i-3,by omega⟩
  let x := a (n+1)*a (n+2)
  have xp : 0 < x := Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega))
  have bound {j : ℕ} (jp : 0 < j) (upper : j ≤ k+2) :=
    before_birth hq jp (fun l lp jl => fresh l lp (by omega))
  have xcap : x ≤ q^4 := by
    have h := Nat.mul_le_mul (bound (by omega : 0 < n+1) (by omega)).1 (bound (by omega : 0 < n+2) (by omega)).1
    dsimp [x]; convert h using 1; ring
  have all_le {r : ℕ} (rp : r.Prime) (d : r ∣ x) : r ≤ p := by
    rcases rp.dvd_mul.mp d with dl|dr
    · have := (bound (by omega : 0 < n+1) (by omega)).2 r rp dl
      exact neighbors r rp (lt_of_le_of_ne this (fun e => fresh _ (by omega) (by omega) (e ▸ dl)))
    · have := (bound (by omega : 0 < n+2) (by omega)).2 r rp dr
      exact neighbors r rp (lt_of_le_of_ne this (fun e => fresh _ (by omega) (by omega) (e ▸ dr)))
  have S := output_spec n
  have sel : thePrime x=p := (Nat.prime_dvd_prime_iff_eq S.1 hp).mp (eq ▸ S.2.1.2.2)
  by_cases kernel : PrimorialKernel x
  · have pd : primorial (p-1) ∣ x := by
      rw [primorial_eq_prod_primesLE]
      apply Finset.prod_primes_dvd
      · intro u hu; exact (Nat.mem_primesLE.mp hu).2.prime
      · intro u hu
        obtain ⟨lb,up⟩ := Nat.mem_primesLE.mp hu
        by_contra absent
        have := (kernel_isLeast xp kernel).2 (show u ∈ _ from ⟨up,absent⟩)
        omega
    exact massive.not_ge ((Nat.le_of_dvd xp pd).trans xcap)
  · have maxp : gpf x ≤ p := by
      apply Finset.sup_le
      intro u hu
      exact all_le (Nat.prime_of_mem_primeFactors hu) (Nat.dvd_of_mem_primeFactors hu)
    have picklt := (gap_isGreatest xp kernel).1.2.1
    omega

end PrimeGap378233
#print axioms PrimeGap378233.absent_term_until_successor
