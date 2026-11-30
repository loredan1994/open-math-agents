import SemiprimeRelease

namespace Lag357992
open OMA.S_oeis_a357992
variable {a : ℕ → ℕ}

/-- A prime q in (p,2p) that has not yet occurred as a factor caps the
least unused multiples. If s*p is followed by a second carrier of p, that
carrier is t*p for a different prime t, and p is emitted three steps after s*p. -/
theorem adjacent_semiprime (h : IsSeq a) {n s p q : ℕ}
    (hs : s.Prime) (hp : p.Prime) (hq : q.Prime) (pq : p < q) (small : q < 2*p)
    (x : a (n+3)=s*p) (missing : ∀ j ≤ n+2, a j ≠ p)
    (unused : ∀ j ≤ n+2, ¬q ∣ a j) (adj : p ∣ a (n+4)) :
    ∃ t, t.Prime ∧ t ≠ s ∧ a (n+4)=t*p ∧ a (n+6)=p := by
  have pick := semiprime_selector h hs hp x missing
  have sd := (sel_spec h n).2.2.1
  rw [pick] at sd
  have sp : s ≠ p := by
    intro same
    have leg := (sel_spec h n).2.2.2.2
    rw [pick,same] at leg
    have large : p < a (n+3) := by
      rw [x]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hs.one_lt hp.pos
    obtain ⟨j,hj,eq⟩ := smaller_seen h leg hp.pos (dvd_refl _) large
    exact missing j hj eq
  have qx : ¬q ∣ a (n+3) := by
    rw [x]
    intro d
    rcases hq.dvd_mul.mp d with ds|dp
    · exact unused _ (by omega) (ds.trans sd)
    · exact pq.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp dp).symm
  let t := sel a h (n+1)
  obtain ⟨gt,_,source,out,leg⟩ := sel_spec h (n+1)
  change 1 < t at gt
  change t ∣ a (n+2) at source
  change t ∣ a (n+4) at out
  have prim : t.Prime ∧ ¬ p ∣ t := by
    rcases leg with mem|⟨empty,radEq⟩
    · obtain ⟨m,nd⟩ := Finset.mem_filter.mp mem
      have ht : t.Prime := Nat.prime_of_mem_primeFactors m
      change ¬ t ∣ a (n+3) at nd
      refine ⟨ht, fun dp => nd ?_⟩
      rw [← (Nat.prime_dvd_prime_iff_eq hp ht).mp dp,x]
      exact dvd_mul_left _ _
    · change t = rad (a (n+2)) at radEq
      have div : t ∣ s*p := by
        rw [← x,radEq,rad]
        apply (Nat.prod_primeFactors_dvd_iff (pos_term h _).ne').mpr
        intro u um
        apply (Nat.prime_of_mem_primeFactors um).mem_primeFactors _ (pos_term h _).ne'
        by_contra no
        have mem : u ∈ newPrimes (a (n+2)) (a (n+3)) := Finset.mem_filter.mpr ⟨um,no⟩
        simp [show newPrimes (a (n+2)) (a (n+3))=∅ from empty] at mem
      obtain ⟨j,hj,ej⟩ := radical_seen h (n+2)
      rw [← radEq] at ej
      have pt : ¬p ∣ t := by
        rintro ⟨k,ek⟩
        have dk : p*k ∣ p*s := by simpa only [ek,Nat.mul_comm s p] using div
        rcases (Nat.dvd_prime hs).mp ((Nat.mul_dvd_mul_iff_left hp.pos).mp dk) with one|sam
        · exact missing j hj (by simpa [ek,one] using ej)
        · exact earlier_ne h (show j<n+3 by omega) (by simpa [ek,sam,x,Nat.mul_comm p s] using ej)
      have ds := (hp.coprime_iff_not_dvd.mpr pt).symm.dvd_of_dvd_mul_right div
      have ts := ((Nat.dvd_prime hs).mp ds).resolve_left (by omega)
      exact ⟨ts ▸ hs,pt⟩
  obtain ⟨ht,pt⟩ := prim
  have cap : a (n+4) ≤ t*q := by
    by_contra! bad
    obtain ⟨j,hj,eq⟩ := smaller_seen h (sel_spec h (n+1)).2.2.2.2 (Nat.mul_pos ht.pos hq.pos)
      (dvd_mul_right t q) bad
    have dv : q ∣ a j := eq ▸ dvd_mul_left _ _
    by_cases eqj : j=n+3
    · exact qx (eqj ▸ dv)
    · exact unused j (by omega) dv
  obtain ⟨v,ev⟩ := out
  obtain ⟨k,ek⟩ := (hp.dvd_mul.mp (ev ▸ adj : p ∣ t*v)).resolve_left pt
  rw [ev] at cap
  have vle := Nat.le_of_mul_le_mul_left cap ht.pos
  have kp : 0 < k := by
    by_contra! kz
    have pos := pos_term h (n+4)
    simp [ev,ek,show k=0 by omega] at pos
  have k1 : k=1 := by
    by_contra ne
    have lower := Nat.mul_le_mul_left p (show 2 ≤ k by omega)
    omega
  have y : a (n+4)=t*p := by simpa [ek,k1] using ev
  have ts : t ≠ s := by
    intro eq
    exact earlier_ne h (show n+3<n+4 by omega) (by rw [x,y,eq])
  have qy : ¬q ∣ a (n+4) := by
    rw [y]
    intro d
    rcases hq.dvd_mul.mp d with dt|dp
    · exact unused _ (by omega) (dt.trans source)
    · exact pq.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp dp).symm
  have free : ∀ j ≤ n+4, a j ≠ s*q := by
    intro j hj eq
    have dv : q ∣ a j := eq ▸ dvd_mul_left _ _
    rcases (show j≤n+2 ∨ j=n+3 ∨ j=n+4 by omega) with early|rfl|rfl
    · exact unused _ early dv
    · exact qx dv
    · exact qy dv
  have dz := prime_pair_drops (n:=n+2) h hp hs ht ts.symm sp x y hq.pos small free
  refine ⟨t,ht,ts,y,?_⟩
  apply isolated_semiprime (n:=n+1) h hp ht y _ dz
  intro j hj eq
  by_cases ee : j=n+3
  · have big : p < s*p := by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hs.one_lt hp.pos
    exact big.ne ((ee ▸ eq).symm.trans x)
  · exact missing _ (by omega) eq

/-- Before the next prime factor q appears, any semiprime carrying a missing
p emits p within two or three further sequence positions. -/
theorem late_semiprime_lag (h : IsSeq a) {n s p q : ℕ}
    (hp : p.Prime) (hs : s.Prime) (hq : q.Prime) (pq : p < q) (small : q < 2*p)
    (x : a (n+3)=s*p) (missing : ∀ j ≤ n+2, a j ≠ p)
    (unused : ∀ j ≤ n+2, ¬q ∣ a j) : a (n+5)=p ∨ a (n+6)=p := by
  by_cases adj : p ∣ a (n+4)
  · obtain ⟨_,_,_,_,late⟩ := adjacent_semiprime h hs hp hq pq small x missing unused adj
    exact Or.inr late
  · exact Or.inl (isolated_semiprime h hp hs x missing adj)

end Lag357992
#print axioms Lag357992.adjacent_semiprime
#print axioms Lag357992.late_semiprime_lag
