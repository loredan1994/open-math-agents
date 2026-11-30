import Result
namespace Sycamore357994
open OMA.S_oeis_a357994

/-- Whenever an even term is twice a positive power of an odd prime, either
this term chose p, or the very next selector is p or the kernel 2p. -/
theorem selector_at_twice_power {p i k : ℕ} (hp : p.Prime) (odd : p ≠ 2)
    (hi : 3 ≤ i) (hk : 0 < k) (eq : a i = 2*p^k) :
    sel i = p ∨ sel (i+1) = p ∨ sel (i+1) = 2*p := by
  obtain ⟨hr,hs,hprev,_⟩ := sel_spec hi
  have hdiv := sel_dvd hi
  rw [eq] at hdiv
  by_cases h2 : 2 ∣ sel i
  · have evenprev := h2.trans hprev
    have hl := sel_legal (i:=i+1) (by omega)
    rw [show i+1-1=i by omega,show i+1-2=i-1 by omega,eq] at hl
    rcases hl with fresh | ⟨_,kernel⟩
    · obtain ⟨hpr,hpd,hn⟩ := fresh
      rcases hpr.dvd_mul.mp hpd with two|power
      · have h := (Nat.dvd_prime Nat.prime_two).mp two
        have e := h.resolve_left hpr.ne_one
        exact False.elim (hn (e ▸ evenprev))
      · exact Or.inr (Or.inl (Nat.prime_eq_prime_of_dvd_pow hpr hp power))
    · right; right
      rw [kernel,Nat.primeFactors_mul (by decide) (pow_ne_zero k hp.ne_zero),
        Nat.primeFactors_prime_pow hk.ne' hp,Nat.prime_two.primeFactors]
      simp [Finset.prod_insert,Ne.symm odd]
  · have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
    have rd := cop.dvd_of_dvd_mul_left hdiv
    exact Or.inl (PrimePermutation.Coverage.selector_of_power hp hr hs rd)

/-- For any odd prime, one of two concrete selectors occurs at arbitrarily
late indices. The second alternative uses the squarefree-kernel fallback. -/
theorem selector_dichotomy {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) :
    (∀ N : ℕ, ∃ i ≥ N, sel i = p) ∨ (∀ N : ℕ, ∃ i ≥ N, sel i = 2*p) := by
  by_cases recurring : ∀ N : ℕ, ∃ i ≥ N, sel i = p
  · exact Or.inl recurring
  push Not at recurring
  obtain ⟨B,hB⟩ := recurring
  right
  intro N
  let T := max 3 (max B N)
  let L := (seqList T).toFinset.sup id
  let k := L+1
  have pk : 2^k ≤ p^k := Nat.pow_le_pow_left hp.two_le k
  have large : L < 2*p^k := by
    have lt : k < 2^k := Nat.lt_two_pow_self
    dsimp [k] at pk lt ⊢
    omega
  obtain ⟨i,hi,eq⟩ := all_evens (Nat.mul_pos (by decide : 0 < 2) (pow_pos hp.pos k)) (dvd_mul_right 2 _)
  have it : T < i := by
    by_contra! small
    have mem := in_history (k:=T) hi (by omega)
    have bound : a i ≤ L := Finset.le_sup (f:=id) (List.mem_toFinset.mpr mem)
    omega
  have i3 : 3 ≤ i := (le_max_left 3 (max B N)).trans it.le
  have ib : B ≤ i := (le_max_left B N).trans ((le_max_right 3 (max B N)).trans it.le)
  have iN : N ≤ i := (le_max_right B N).trans ((le_max_right 3 (max B N)).trans it.le)
  rcases selector_at_twice_power hp odd i3 (Nat.succ_pos L) eq with h|h|h
  · exact False.elim (hB i ib h)
  · exact False.elim (hB (i+1) (by omega) h)
  · exact ⟨i+1,by omega,h⟩

end Sycamore357994
#print axioms Sycamore357994.selector_at_twice_power
#print axioms Sycamore357994.selector_dichotomy
