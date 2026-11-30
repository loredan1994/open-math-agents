import CompositeDescent

namespace Lag357992
open OMA.S_oeis_a357992
variable {a : ℕ → ℕ}

/-- A selector coprime to a carried p can only emit its product with p
while q is absent and q < 2p. -/
theorem cofactor_eq_before (h : IsSeq a) {p q k : ℕ} (hp : p.Prime) (hq : 0 < q)
    (short : q < 2*p) (absent : ∀ j ≤ k+2, ¬q ∣ a j) (carry : p ∣ a (k+3))
    (cop : ¬p ∣ sel a h k) : a (k+3)=sel a h k*p := by
  let d := sel a h k
  have hd : 0 < d := (sel_spec h k).1.le.trans_lt' (by decide : 0<1)
  have cap := prebirth_cap h hq absent
  obtain ⟨v,eq⟩ := (sel_spec h k).2.2.2.1
  change a (k+3)=d*v at eq
  change a (k+3) ≤ d*q at cap
  obtain ⟨t,vt⟩ := (hp.dvd_mul.mp (eq ▸ carry : p ∣ d*v)).resolve_left cop
  rw [eq] at cap
  have vsmall := Nat.le_of_mul_le_mul_left cap hd
  have pos : 0 < t := by
    by_contra! zero
    have := pos_term h (k+3)
    simp [eq,vt,show t=0 by omega] at this
  have one : t=1 := by
    by_contra notone
    have := Nat.mul_le_mul_left p (show 2 ≤ t by omega)
    omega
  simpa [one,vt] using eq

/-- Any carrier in this prefix is produced by a radical fallback. Its
selector divides the intervening term as well as the lagged term. -/
theorem prefix_carrier_fallback (h : IsSeq a) {p q k N : ℕ} (hp : p.Prime) (hq : q.Prime)
    (short : q<2*p) (missing : ∀ j ≤ N, a j ≠ p)
    (noSemi : ∀ j ≤ N, ∀ s, s.Prime → a j ≠ s*p)
    (absent : ∀ j ≤ N, ¬q ∣ a j) (idx : k+3 ≤ N) (carry : p ∣ a (k+3)) :
    sel a h k = rad (a (k+1)) ∧ sel a h k ∣ a (k+2) := by
  have leg := (sel_spec h k).2.2.2.2
  rcases leg with mem|⟨empty,radical⟩
  · exfalso
    have hs := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp mem).1
    by_cases sp : p ∣ sel a h k
    · have ps := (Nat.prime_dvd_prime_iff_eq hp hs).mp sp
      have pl := Nat.le_of_dvd (pos_term h _) carry
      have ne := missing (k+3) idx
      obtain ⟨j,hj,ej⟩ := smaller_seen h (Or.inl mem) hp.pos (ps ▸ dvd_refl _) (by omega)
      exact missing j (by omega) ej
    · exact noSemi (k+3) idx _ hs
        (cofactor_eq_before h hp hq.pos short (fun j hj => absent j (by omega)) carry sp)
  · refine ⟨radical,?_⟩
    rw [radical,rad]
    apply (Nat.prod_primeFactors_dvd_iff (pos_term h _).ne').mpr
    intro u um
    apply (Nat.prime_of_mem_primeFactors um).mem_primeFactors _ (pos_term h _).ne'
    by_contra miss
    have belongs : u ∈ newPrimes (a (k+1)) (a (k+2)) := Finset.mem_filter.mpr ⟨um,miss⟩
    simp [empty] at belongs

/-- While p and every semiprime s*p are missing as terms and q is absent
as a factor, p cannot divide two consecutive terms. -/
theorem no_adjacent_prefix (h : IsSeq a) {p q N : ℕ} (hp : p.Prime) (hq : q.Prime)
    (short : q<2*p) (missing : ∀ j ≤ N, a j ≠ p)
    (noSemi : ∀ j ≤ N, ∀ s, s.Prime → a j ≠ s*p) (absent : ∀ j ≤ N, ¬q ∣ a j)
    (i : ℕ) (hi : i+1 ≤ N) : ¬ (p ∣ a i ∧ p ∣ a (i+1)) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rintro ⟨dx,dy⟩
    have lower : 3 ≤ i := by
      by_contra! small
      have ni := missing i (by omega)
      interval_cases i
      · exact hp.not_dvd_one (h.1 ▸ dx)
      · have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (h.2.1 ▸ dx)
        exact ni (h.2.1.trans e.symm)
      · have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (h.2.2.1 ▸ dx)
        exact ni (h.2.2.1.trans e.symm)
    obtain ⟨k,rfl⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
    have prior : ¬ p ∣ a (k+2) := fun prev =>
      ih (k+2) (by omega) (by omega) ⟨prev,dx⟩
    have F := prefix_carrier_fallback h hp hq short missing noSemi absent (by omega : k+3 ≤ N) dx
    have G := prefix_carrier_fallback (k:=k+1) h hp hq short missing noSemi absent (by omega) dy
    let d := sel a h k
    let e := sel a h (k+1)
    have db : d ∣ a (k+2) := F.2
    have eb : e ∣ a (k+2) := (sel_spec h (k+1)).2.2.1
    have pd : ¬p ∣ d := fun dvd => prior (dvd.trans db)
    have pe : ¬p ∣ e := fun dvd => prior (dvd.trans eb)
    have x := cofactor_eq_before h hp hq.pos short (fun j hj => absent j (by omega)) dx pd
    have y := cofactor_eq_before (k:=k+1) h hp hq.pos short (fun j hj => absent j (by omega)) dy pe
    change a (k+3)=d*p at x
    change a (k+4)=e*p at y
    have divide : e ∣ d := by
      have ex : e ∣ a (k+3) := G.2
      rw [x] at ex
      exact (hp.coprime_iff_not_dvd.mpr pe).symm.dvd_of_dvd_mul_right ex
    have back : d ∣ e := by
      have eq : e = rad (a (k+2)) := G.1
      rw [eq,rad,← Nat.radical_eq_prod_primeFactors]
      exact (UniqueFactorizationMonoid.dvd_radical_iff (sel_spec h k).2.1.isRadical
        (pos_term h _).ne').mpr db
    have same := Nat.dvd_antisymm back divide
    exact earlier_ne h (by omega : k+3<k+4) (by rw [x,y,same])

end Lag357992
#print axioms Lag357992.cofactor_eq_before
#print axioms Lag357992.prefix_carrier_fallback
#print axioms Lag357992.no_adjacent_prefix
