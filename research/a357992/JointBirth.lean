import BirthOrder
import PrimeBirth
import Mathlib.NumberTheory.Bertrand

namespace Lag357992
open OMA.S_oeis_a357992
variable {a : ℕ → ℕ}

private theorem cap_by {n d v : ℕ} (h : IsSeq a)
    (leg : EligibleSelector (a (n+1)) (a (n+2)) d)
    (hv : 0 < v) (dv : d ∣ v) (fresh : ∀ i ≤ n+2, a i ≠ v) : a (n+3) ≤ v := by
  by_contra! bad
  obtain ⟨i,hi,he⟩ := smaller_seen h leg hv dv bad
  exact fresh i hi he

private theorem fresh_bound {r p v : ℕ} (hp : p.Prime)
    (rp : ¬ p ∣ r) (rv : r ∣ v) (pv : p ∣ v) (hv : 0 < v) (lt : v < r*(2*p)) :
    v = r*p := by
  obtain ⟨u,rfl⟩ := rv
  obtain ⟨k,hk⟩ := (hp.dvd_mul.mp pv).resolve_left rp
  have small := Nat.lt_of_mul_lt_mul_left lt
  have kp : 0 < k := by by_contra! z; simp [hk,show k=0 by omega] at hv
  have k1 : k=1 := by
    by_contra ne
    have ux := Nat.mul_le_mul_left p (show 2 ≤ k by omega)
    omega
  simp [hk,k1]

/-- Two consecutive multiples at the first appearance of p must have the
precise form r*p, s*p, with distinct incoming selectors, regardless of whether
either selector is prime. A prime in (p,2p) is still absent at the first term. -/
theorem joint_second_form (h : IsSeq a) {p n : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬ p ∣ a j) (d1 : p ∣ a (n+3)) (d2 : p ∣ a (n+4)) :
    a (n+4) = sel a h (n+1)*p ∧ sel a h n ≠ sel a h (n+1) ∧
    ∃ t, t.Prime ∧ p < t ∧ t < 2*p ∧ ∀ i ≤ n+3, ¬t ∣ a i := by
  let r := sel a h n
  let s := sel a h (n+1)
  have R := sel_spec h n
  have S := sel_spec h (n+1)
  have rd : r ∣ a (n+1) := R.2.2.1
  have sd : s ∣ a (n+2) := S.2.2.1
  have rp : ¬ p ∣ r := fun hd => fresh _ (by omega) (hd.trans rd)
  have sp : ¬ p ∣ s := fun hd => fresh _ (by omega) (hd.trans sd)
  have x : a (n+3)=r*p := first_factor_form h hp fresh d1
  obtain ⟨t,ht,pt,le⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have tlt : t < 2*p := by
    apply lt_of_le_of_ne le
    intro eq
    have nd := (Nat.prime_dvd_prime_iff_eq Nat.prime_two ht).mp
      (show 2 ∣ t from eq ▸ dvd_mul_right _ _)
    have := hp.two_le
    omega
  have bi : birth h p hp = n+3 := by
    apply le_antisymm (birth_le h hp d1)
    by_contra! sm
    exact fresh _ (by omega) (birth_div h p hp)
  have td0 : ∀ i ≤ n+3, ¬ t ∣ a i := by
    intro i hi hd
    have := birth_strict h hp ht pt
    have := birth_le h ht hd
    omega
  have ycap := cap_by h S.2.2.2.2 (Nat.mul_pos (show 0 < s by have := S.1; dsimp [s]; omega) ht.pos)
    (dvd_mul_right s t) (fun i hi eq => td0 i hi (eq ▸ dvd_mul_left _ _))
  have y : a (n+4)=s*p := fresh_bound hp sp S.2.2.2.1 d2 (pos_term h _)
    (lt_of_le_of_lt ycap (Nat.mul_lt_mul_of_pos_left tlt (show 0 < s by have := S.1; dsimp [s]; omega)))
  have rs : r ≠ s := by
    intro eq
    exact earlier_ne h (show n+3<n+4 by omega) (by rw [x,y,eq])
  exact ⟨y,rs,t,ht,pt,tlt,td0⟩

/-- If the first two terms carrying p select prime divisors and are consecutive,
p is emitted on the third step after the first carrier. -/
theorem joint_prime_selector_birth (h : IsSeq a) {p n : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬ p ∣ a j)
    (d1 : p ∣ a (n+3)) (d2 : p ∣ a (n+4))
    (pr : (sel a h n).Prime) (ps : (sel a h (n+1)).Prime) : a (n+6) = p := by
  let r := sel a h n
  let s := sel a h (n+1)
  change r.Prime at pr
  change s.Prime at ps
  have R := sel_spec h n
  have S := sel_spec h (n+1)
  have rd : r ∣ a (n+1) := R.2.2.1
  have sd : s ∣ a (n+2) := S.2.2.1
  have rp : ¬ p ∣ r := fun hd => fresh _ (by omega) (hd.trans rd)
  have sp : ¬ p ∣ s := fun hd => fresh _ (by omega) (hd.trans sd)
  have x : a (n+3)=r*p := first_factor_form h hp fresh d1
  obtain ⟨y,rs,t,ht,pt,tlt,td0⟩ := joint_second_form h hp fresh d1 d2
  change a (n+4) = s*p at y
  change r ≠ s at rs
  have r_not_y : ¬ r ∣ a (n+4) := by
    rw [y]
    intro hd
    rcases pr.dvd_mul.mp hd with d|d
    · exact rs ((Nat.prime_dvd_prime_iff_eq pr ps).mp d)
    · have e := (Nat.prime_dvd_prime_iff_eq pr hp).mp d
      exact rp (e ▸ dvd_refl p)
  have rmem : r ∈ newPrimes (a (n+3)) (a (n+4)) :=
    Finset.mem_filter.mpr ⟨pr.mem_primeFactors (x ▸ dvd_mul_right _ _) (pos_term h _).ne',r_not_y⟩
  have rz : r ∣ a (n+5) := by
    rcases (h.2.2.2 (n+2)).1.2.2 with ⟨u,um,ud⟩ | ⟨empty,_⟩
    · obtain ⟨ux,un⟩ := Finset.mem_filter.mp um
      have up := Nat.prime_of_mem_primeFactors ux
      have dv : u ∣ a (n+3) := Nat.dvd_of_mem_primeFactors ux
      rw [x] at dv
      rcases up.dvd_mul.mp dv with dr|dp
      · rwa [(Nat.prime_dvd_prime_iff_eq up pr).mp dr] at ud
      · exact False.elim (un ((Nat.prime_dvd_prime_iff_eq up hp).mp dp ▸ d2))
    · simp [show newPrimes (a (n+3)) (a (n+4))=∅ from empty] at rmem
  have td1 : ¬ t ∣ a (n+4) := by
    rw [y]
    intro hd
    rcases ht.dvd_mul.mp hd with ds|dp
    · exact td0 _ (by omega) (ds.trans sd)
    · exact pt.ne ((Nat.prime_dvd_prime_iff_eq ht hp).mp dp).symm
  have zcap : a (n+5) ≤ r*t := by
    apply cap_by (n:=n+2) h (Or.inl rmem) (Nat.mul_pos pr.pos ht.pos) (dvd_mul_right _ _)
    intro i hi eq
    have div : t ∣ a i := eq ▸ dvd_mul_left _ _
    by_cases hi0 : i ≤ n+3
    · exact td0 i hi0 div
    · exact td1 ((show i=n+4 by omega) ▸ div)
  have zmiss : ¬ p ∣ a (n+5) := by
    intro dp
    have z := fresh_bound hp rp rz dp (pos_term h _)
      (lt_of_le_of_lt zcap (Nat.mul_lt_mul_of_pos_left tlt pr.pos))
    exact earlier_ne h (show n+3<n+5 by omega) (x.trans z.symm)
  have pm : p ∈ newPrimes (a (n+4)) (a (n+5)) :=
    Finset.mem_filter.mpr ⟨hp.mem_primeFactors d2 (pos_term h _).ne',zmiss⟩
  have freshp : ∀ j ≤ n+5, a j ≠ p := by
    intro j hj e
    rcases (show j≤n+2 ∨ j=n+3 ∨ j=n+4 ∨ j=n+5 by omega) with early|rfl|rfl|rfl
    · exact fresh _ early (e ▸ dvd_refl _)
    · have := Nat.mul_lt_mul_of_pos_right pr.one_lt hp.pos
      simp only [one_mul] at this
      omega
    · have := Nat.mul_lt_mul_of_pos_right ps.one_lt hp.pos
      simp only [one_mul] at this
      omega
    · exact zmiss (e ▸ dvd_refl _)
  have bound : a (n+6) ≤ p := cap_by (n:=n+3) h (Or.inl pm) hp.pos (dvd_refl p) freshp
  by_contra ne
  have lt : a (n+6) < p := by omega
  rcases (h.2.2.2 (n+3)).1.2.2 with ⟨u,um,ud⟩|⟨empty,_⟩
  · obtain ⟨uy,_⟩ := Finset.mem_filter.mp um
    have up := Nat.prime_of_mem_primeFactors uy
    have dv : u ∣ a (n+4) := Nat.dvd_of_mem_primeFactors uy
    rw [y] at dv
    rcases up.dvd_mul.mp dv with ds|dp
    · have su : s ∣ a (n+6) := (Nat.prime_dvd_prime_iff_eq up ps).mp ds ▸ ud
      have yl := Nat.le_mul_of_pos_left p ps.pos
      have low : a (n+6) < a (n+4) := by omega
      obtain ⟨j,hj,eq⟩ := smaller_seen h S.2.2.2.2 (pos_term h _) su low
      exact earlier_ne h (show j<n+6 by omega) eq
    · have pd : p ∣ a (n+6) := (Nat.prime_dvd_prime_iff_eq up hp).mp dp ▸ ud
      exact (Nat.not_le_of_lt lt) (Nat.le_of_dvd (pos_term h _) pd)
  · simp [show newPrimes (a (n+4)) (a (n+5))=∅ from empty] at pm

/-- For every prime-selector birth, the prime is a term at the second or
third following index. -/
theorem prime_selector_lag (h : IsSeq a) {p n : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬ p ∣ a j) (div : p ∣ a (n+3))
    (pr : (sel a h n).Prime) : a (n+5)=p ∨ a (n+6)=p := by
  by_cases joint : p ∣ a (n+4)
  · exact Or.inr (joint_prime_selector_birth h hp fresh div joint pr
      (second_selector_prime h hp fresh div pr))
  · exact Or.inl (prime_selector_birth h hp fresh div pr joint)

end Lag357992
#print axioms Lag357992.prime_selector_lag
#print axioms Lag357992.joint_prime_selector_birth
