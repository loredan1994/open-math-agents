import LagSelectors
namespace Lag357992
open OMA.S_oeis_a357992

/-- The squarefree kernel of every term has already been emitted, possibly
at this position. Every transition selector is itself squarefree. -/
theorem radical_seen {a : ℕ → ℕ} (h : IsSeq a) (i : ℕ) :
    ∃ k ≤ i, a k = rad (a i) := by
  by_cases hi : i < 3
  · refine ⟨i,le_rfl,?_⟩
    have sf : Squarefree (a i) := by
      interval_cases i
      · simpa [h.1] using (squarefree_one : Squarefree (1 : ℕ))
      · simpa [h.2.1] using Nat.prime_two.squarefree
      · simpa [h.2.2.1] using Nat.prime_three.squarefree
    exact (Nat.prod_primeFactors_of_squarefree sf).symm
  obtain ⟨n,rfl⟩ : ∃ n, i=n+3 := ⟨i-3,by omega⟩
  let x := a (n+3)
  have xpos : 0 < x := pos_term h _
  have rdx : rad x ∣ x := Nat.prod_primeFactors_dvd _
  by_cases eq : rad x = x
  · exact ⟨n+3,le_rfl,eq.symm⟩
  have lt := lt_of_le_of_ne (Nat.le_of_dvd xpos rdx) eq
  obtain ⟨_,sq,_,dvd,leg⟩ := sel_spec h n
  have rd : sel a h n ∣ rad x := by
    rw [rad,← Nat.radical_eq_prod_primeFactors]
    exact (UniqueFactorizationMonoid.dvd_radical_iff sq.isRadical xpos.ne').mpr dvd
  obtain ⟨k,hk,ek⟩ := smaller_seen h leg (Nat.pos_of_dvd_of_pos rdx xpos) rd lt
  exact ⟨k,by omega,ek⟩

/-- A radical fallback never emits the squarefree kernel of its own source:
that value was already in the history before the choice. -/
theorem fallback_proper {a : ℕ → ℕ} (h : IsSeq a) (n : ℕ)
    (fallback : newPrimes (a (n+1)) (a (n+2)) = ∅) : rad (a (n+1)) < a (n+3) := by
  obtain ⟨k,hk,ek⟩ := radical_seen h (n+1)
  have ne : rad (a (n+1)) ≠ a (n+3) := fun e => earlier_ne h (by omega : k<n+3) (ek.trans e)
  rcases (h.2.2.2 n).1.2.2 with ⟨r,mem,_⟩|⟨_,dvd⟩
  · simp [fallback] at mem
  · exact lt_of_le_of_ne (Nat.le_of_dvd (pos_term h _) dvd) ne
/-- A semiprime s*p encountered while p itself is missing must have been
selected by s, even if p has occurred earlier as a factor. -/
theorem semiprime_selector {a : ℕ → ℕ} (h : IsSeq a) {n s p : ℕ}
    (hs : s.Prime) (hp : p.Prime) (eq : a (n+3) = s*p)
    (missing : ∀ j ≤ n+2, a j ≠ p) : sel a h n = s := by
  let r := sel a h n
  obtain ⟨gt,_,_,out,leg⟩ := sel_spec h n
  change 1 < r at gt
  change r ∣ a (n+3) at out
  rw [eq] at out
  by_cases pr : p ∣ r
  · obtain ⟨u,ru⟩ := pr
    have pu : p*u ∣ p*s := by simpa [ru,mul_comm s p] using out
    have us := (Nat.mul_dvd_mul_iff_left hp.pos).mp pu
    rcases (Nat.dvd_prime hs).mp us with one|same
    · have rp : r=p := by simp [ru,one]
      have bigger : p < a (n+3) := by
        rw [eq]; simpa using (Nat.mul_lt_mul_of_pos_right hs.one_lt hp.pos)
      obtain ⟨j,hj,ej⟩ := smaller_seen h leg hp.pos (rp ▸ dvd_refl p) bigger
      exact False.elim (missing j hj ej)
    · have full : r = a (n+3) := by rw [ru,same,eq,mul_comm]
      rcases leg with mem|⟨empty,radical⟩
      · have prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp mem).1
        change r.Prime at prime
        have pd : p ∣ r := by rw [ru]; exact dvd_mul_right .. 
        have pe := (Nat.prime_dvd_prime_iff_eq hp prime).mp pd
        have low := Nat.mul_lt_mul_of_pos_left hs.one_lt hp.pos
        simp only [mul_one] at low
        rw [ru,same] at pe
        omega
      · have lower := fallback_proper h n empty
        change r = rad (a (n+1)) at radical
        omega
  · have cop := (hp.coprime_iff_not_dvd.mpr pr).symm
    have rs := cop.dvd_of_dvd_mul_right out
    exact ((Nat.dvd_prime hs).mp rs).resolve_left (by omega)
end Lag357992
#print axioms Lag357992.semiprime_selector
#print axioms Lag357992.radical_seen
#print axioms Lag357992.fallback_proper
