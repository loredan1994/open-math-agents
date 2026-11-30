import LagSelectors

namespace Lag357992
open OMA.S_oeis_a357992

variable {a : ℕ → ℕ}

/-- A fresh prime that disappears immediately is eligible two steps after
its introduction. The only competitors below it come from a prime dividing
the incoming selector and absent from the intervening term. -/
theorem birth_two_or_competitor (h : IsSeq a) {n p : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬ p ∣ a j) (div : p ∣ a (n+3))
    (miss : ¬ p ∣ a (n+4)) :
    a (n+5) = p ∨ (a (n+5) < p ∧ ∃ s, s.Prime ∧ s ∣ sel a h n ∧
      ¬ s ∣ a (n+4) ∧ s ∣ a (n+5) ∧ s ≠ sel a h n) := by
  have birth := first_factor_form h hp fresh div
  have hr := (sel_spec h n).1
  have newp : p ∈ newPrimes (a (n+3)) (a (n+4)) :=
    Finset.mem_filter.mpr ⟨hp.mem_primeFactors div (pos_term h _).ne',miss⟩
  have novel : ∀ k ≤ n+4, a k ≠ p := by
    intro k hk eq
    rcases (show k ≤ n+2 ∨ k=n+3 ∨ k=n+4 by omega) with early|rfl|rfl
    · exact fresh k early (eq ▸ dvd_refl _)
    · have gt : p < sel a h n * p := by
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hr hp.pos
      omega
    · exact miss (eq ▸ dvd_refl _)
  have rule := h.2.2.2 (n+2)
  have upper : a (n+5) ≤ p := rule.2 ⟨hp.pos,novel,Or.inl ⟨p,newp,dvd_refl _⟩⟩
  by_cases eq : a (n+5)=p
  · exact Or.inl eq
  have lt : a (n+5)<p := by omega
  refine Or.inr ⟨lt,?_⟩
  rcases rule.1.2.2 with ⟨s,mem,sv⟩|⟨empty,_⟩
  · obtain ⟨sx,sm⟩ := Finset.mem_filter.mp mem
    have hs := Nat.prime_of_mem_primeFactors sx
    have sb : s ∣ a (n+3) := Nat.dvd_of_mem_primeFactors sx
    rw [birth] at sb
    have sr : s ∣ sel a h n := by
      rcases hs.dvd_mul.mp sb with sr|sp
      · exact sr
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hs hp).mp sp
        have lower := Nat.le_of_dvd (pos_term h (n+5)) sv
        omega
    refine ⟨s,hs,sr,sm,sv,?_⟩
    rintro rfl
    have svlt : a (n+5) < a (n+3) := by
      have large : p ≤ sel a h n*p := Nat.le_mul_of_pos_left p (by omega)
      omega
    obtain ⟨k,hk,eq⟩ := smaller_seen h (sel_spec h n).2.2.2.2 (pos_term h _) sv svlt
    exact earlier_ne h (show k < n+5 by omega) eq
  · have e : newPrimes (a (n+3)) (a (n+4)) = ∅ := empty
    simp [e] at newp

theorem prime_selector_birth (h : IsSeq a) {n p : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬ p ∣ a j) (div : p ∣ a (n+3))
    (prime_sel : (sel a h n).Prime) (miss : ¬ p ∣ a (n+4)) : a (n+5) = p := by
  rcases birth_two_or_competitor h hp fresh div miss with eq|⟨_,s,hs,sr,_,_,ne⟩
  · exact eq
  · exact False.elim (ne ((Nat.prime_dvd_prime_iff_eq hs prime_sel).mp sr))

/-- At the step immediately after a fresh-prime introduction, a radical
fallback can only select a divisor of the preceding selector. -/
theorem second_selector_prime_or_dvd (h : IsSeq a) {n p : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬ p ∣ a j) (div : p ∣ a (n+3)) :
    (sel a h (n+1)).Prime ∨ sel a h (n+1) ∣ sel a h n := by
  have born := first_factor_form h hp fresh div
  obtain ⟨_,_,_,_,leg⟩ := sel_spec h (n+1)
  rcases leg with mem|⟨empty,eq⟩
  · exact Or.inl (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp mem).1)
  · right
    rw [eq]
    apply Finset.prod_primes_dvd
    · intro q hq
      exact (Nat.prime_of_mem_primeFactors hq).prime
    · intro q hq
      have hq' := Nat.prime_of_mem_primeFactors hq
      have dvd : q ∣ a (n+3) := by
        by_contra miss
        have mem : q ∈ newPrimes (a (n+2)) (a (n+3)) :=
          Finset.mem_filter.mpr ⟨hq,miss⟩
        have e : newPrimes (a (n+2)) (a (n+3)) = ∅ := empty
        simp [e] at mem
      rw [born] at dvd
      rcases hq'.dvd_mul.mp dvd with qr|qp
      · exact qr
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq' hp).mp qp
        exact False.elim (fresh _ (by omega) (Nat.dvd_of_mem_primeFactors hq))

theorem second_selector_prime (h : IsSeq a) {n p : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬ p ∣ a j) (div : p ∣ a (n+3))
    (incoming : (sel a h n).Prime) : (sel a h (n+1)).Prime := by
  rcases second_selector_prime_or_dvd h hp fresh div with pr|dvd
  · exact pr
  · have hs := (sel_spec h (n+1)).1
    have eq := ((Nat.dvd_prime incoming).mp dvd).resolve_left (by omega)
    rwa [eq]

theorem birth_after_carried_selector (h : IsSeq a) {n p : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬ p ∣ a j) (div : p ∣ a (n+3))
    (carried : sel a h n ∣ a (n+4)) (miss : ¬ p ∣ a (n+4)) :
    a (n+5) = p := by
  rcases birth_two_or_competitor h hp fresh div miss with eq|⟨_,s,_,sr,sm,_,_⟩
  · exact eq
  · exact False.elim (sm (sr.trans carried))

/-- In two consecutive radical fallbacks around a fresh-prime introduction
the selector stays equal. Its prime factors are exactly the prime factors
of the intervening old term. -/
theorem double_fallback_selector_eq (h : IsSeq a) {n p : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬ p ∣ a j) (div : p ∣ a (n+3))
    (fallback₁ : newPrimes (a (n+1)) (a (n+2)) = ∅)
    (fallback₂ : newPrimes (a (n+2)) (a (n+3)) = ∅) :
    sel a h (n+1) = sel a h n := by
  have geteq {x y r} (empty : newPrimes x y = ∅) (eligible : EligibleSelector x y r) :
      r = rad x := by
    rcases eligible with m|⟨_,eq⟩
    · simp [empty] at m
    · exact eq
  have supports {x y q} (empty : newPrimes x y = ∅) (mem : q ∈ x.primeFactors) :
      q ∣ y := by
    by_contra miss
    have m : q ∈ newPrimes x y := Finset.mem_filter.mpr ⟨mem,miss⟩
    simp [empty] at m
  have rEq := geteq fallback₁ (sel_spec h n).2.2.2.2
  have sEq := geteq fallback₂ (sel_spec h (n+1)).2.2.2.2
  have born := first_factor_form h hp fresh div
  have prev := (sel_spec h n).2.2.1
  have same : (a (n+2)).primeFactors = (a (n+1)).primeFactors := by
    ext q
    constructor
    · intro m
      have pq := Nat.prime_of_mem_primeFactors m
      have dq := supports fallback₂ m
      rw [born] at dq
      rcases pq.dvd_mul.mp dq with dr|dp
      · exact pq.mem_primeFactors (dr.trans prev) (pos_term h _).ne'
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq pq hp).mp dp
        exact False.elim (fresh _ (by omega) (Nat.dvd_of_mem_primeFactors m))
    · intro m
      exact (Nat.prime_of_mem_primeFactors m).mem_primeFactors (supports fallback₁ m)
        (pos_term h _).ne'
  rw [sEq,rEq]
  simp only [rad,same]

end Lag357992
#print axioms Lag357992.prime_selector_birth
