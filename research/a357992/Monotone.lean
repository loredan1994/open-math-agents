import OMAStatements.S_oeis_a357992
import Mathlib.NumberTheory.Bertrand

namespace Lagged.Monotone
open OMA.S_oeis_a357992

private theorem positive {a : ℕ → ℕ} (h : IsSeq a) : ∀ i, 0 < a i
  | 0 => by rw [h.1]; decide
  | 1 => by rw [h.2.1]; decide
  | 2 => by rw [h.2.2.1]; decide
  | n+3 => (h.2.2.2 n).1.1

private theorem no_new {x y : ℕ} (sub : x.primeFactors ⊆ y.primeFactors) :
    newPrimes x y = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p mem
  obtain ⟨hx, hn⟩ := Finset.mem_filter.mp mem
  exact hn (Nat.dvd_of_mem_primeFactors (sub hx))

private theorem fallback {a : ℕ → ℕ} (h : IsSeq a) (n : ℕ)
    (sub : (a (n+1)).primeFactors ⊆ (a (n+2)).primeFactors) :
    rad (a (n+1)) ∣ a (n+3) ∧
    ∀ m, 0 < m → (∀ k ≤ n+2, a k ≠ m) → rad (a (n+1)) ∣ m → a (n+3) ≤ m := by
  have empty := no_new sub
  obtain ⟨hadm,least⟩ := h.2.2.2 n
  refine ⟨?_, fun m hm fresh divides => least ⟨hm,fresh,Or.inr ⟨empty,divides⟩⟩⟩
  rcases hadm.2.2 with ⟨p,mem,_⟩ | ⟨_,dvd⟩
  · simp [empty] at mem
  · exact dvd

/-- Crossing any finite prefix bound supplies a prime larger than every
prime factor of every prior term. -/
private theorem record_factor {a : ℕ → ℕ} (h : IsSeq a)
    (unbounded : ∀ B, ∃ i p, p.Prime ∧ B < p ∧ p ∣ a i) (N : ℕ) :
    ∃ n ≥ N, ∃ q, q.Prime ∧ q ∣ a (n+3) ∧
      ∀ j < n+3, ∀ t, t.Prime → q ≤ t → ¬ t ∣ a j := by
  classical
  let B := (Finset.range (N+3)).sup a
  have ex : ∃ i, ∃ p, p.Prime ∧ B < p ∧ p ∣ a i := unbounded B
  let i := Nat.find ex
  obtain ⟨q,hq,bq,qi⟩ := Nat.find_spec ex
  have hi : N+3 ≤ i := by
    by_contra! small
    have upper : a i ≤ B := Finset.le_sup (f := a) (Finset.mem_range.mpr small)
    have := Nat.le_of_dvd (positive h i) qi
    omega
  have eq : i-3+3=i := by omega
  refine ⟨i-3,by omega,q,hq,by simpa only [eq] using qi,?_⟩
  rw [eq]
  intro j hj t ht qt td
  exact Nat.find_min ex hj ⟨t,ht,lt_of_lt_of_le bq qt,td⟩

/-- Bertrand's postulate prevents the prime supports of the lagged sequence
from being nested along an entire tail. -/
theorem no_eventually_nested {a : ℕ → ℕ} (h : IsSeq a)
    (unbounded : ∀ B, ∃ i p, p.Prime ∧ B < p ∧ p ∣ a i) :
    ¬ ∃ N, ∀ i ≥ N, (a i).primeFactors ⊆ (a (i+1)).primeFactors := by
  rintro ⟨N, nested⟩
  obtain ⟨n,hn,q,hq,qx,fresh⟩ := record_factor h unbounded N
  let r := rad (a (n+1))
  have rd : r ∣ a (n+1) := Nat.prod_primeFactors_dvd _
  have rp : 0 < r := Nat.pos_of_dvd_of_pos rd (positive h _)
  have qr : ¬ q ∣ r := fun d => fresh (n+1) (by omega) q hq le_rfl (d.trans rd)
  obtain ⟨dx,least⟩ := fallback h n (nested _ (by omega))
  change r ∣ a (n+3) at dx
  obtain ⟨k,k_eq⟩ := dx
  have qk := (hq.dvd_mul.mp (k_eq ▸ qx : q ∣ r*k)).resolve_left qr
  have fresh_rq : ∀ j ≤ n+2, a j ≠ r*q := by
    intro j hj eq
    exact fresh j (by omega) q hq le_rfl (eq ▸ dvd_mul_left _ _)
  have upper := least (r*q) (Nat.mul_pos rp hq.pos) fresh_rq (dvd_mul_right _ _)
  rw [k_eq] at upper
  have kle := Nat.le_of_mul_le_mul_left upper rp
  have kp : 0 < k := by
    by_contra! z
    have := positive h (n+3)
    simp [k_eq,show k=0 by omega] at this
  have qle := Nat.le_of_dvd kp qk
  have xr : a (n+3)=r*q := by rwa [show k=q by omega] at k_eq
  have supp : (a (n+2)).primeFactors = (a (n+1)).primeFactors := by
    apply Finset.Subset.antisymm _ (nested _ (by omega))
    intro p pm
    have pd := Nat.dvd_of_mem_primeFactors (nested (n+2) (by omega) pm)
    have pp := Nat.prime_of_mem_primeFactors pm
    rw [xr] at pd
    rcases pp.dvd_mul.mp pd with pr|pq
    · exact pp.mem_primeFactors (pr.trans rd) (positive h _).ne'
    · have eq := (Nat.prime_dvd_prime_iff_eq pp hq).mp pq
      subst p
      exact False.elim (fresh (n+2) (by omega) q hq le_rfl (Nat.dvd_of_mem_primeFactors pm))
  have radical : rad (a (n+2)) = r := by simp only [r,rad,supp]
  obtain ⟨dy,nextLeast⟩ := fallback h (n+1) (nested _ (by omega))
  rw [show n+1+1=n+2 by omega,radical] at dy nextLeast
  obtain ⟨l,yl⟩ := dy
  have qy := Nat.dvd_of_mem_primeFactors
    (nested (n+3) (by omega) (hq.mem_primeFactors qx (positive h _).ne'))
  have ql := (hq.dvd_mul.mp (yl ▸ qy : q ∣ r*l)).resolve_left qr
  obtain ⟨v,lv⟩ := ql
  have vp : 2 ≤ v := by
    have pos := positive h (n+1+3)
    have diff := (h.2.2.2 (n+1)).1.2.1 (n+3) (by omega)
    by_contra! small
    interval_cases v <;> simp_all
  obtain ⟨t,ht,qt,tle⟩ := Nat.exists_prime_lt_and_le_two_mul q hq.ne_zero
  have strict : t < 2*q := by
    apply lt_of_le_of_ne tle
    intro eq
    have divides : 2 ∣ t := eq ▸ dvd_mul_right _ _
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two ht).mp divides
    have := hq.two_le
    omega
  have ft : ∀ j ≤ n+1+2, a j ≠ r*t := by
    intro j hj je
    by_cases jj : j = n+3
    · subst j
      rw [xr] at je
      exact qt.ne (Nat.eq_of_mul_eq_mul_left rp je)
    · exact fresh j (by omega) t ht qt.le (je ▸ dvd_mul_left _ _)
  have bound := nextLeast (r*t) (Nat.mul_pos rp ht.pos) ft (dvd_mul_right _ _)
  rw [yl] at bound
  have small := Nat.le_of_mul_le_mul_left bound rp
  have big := Nat.mul_le_mul_left q vp
  omega

/-- Direct form for the branch predicate used in the registered recurrence. -/
theorem no_eventually_empty {a : ℕ → ℕ} (h : IsSeq a)
    (unbounded : ∀ B, ∃ i p, p.Prime ∧ B < p ∧ p ∣ a i) :
    ¬ ∃ N, ∀ n ≥ N, newPrimes (a (n+1)) (a (n+2)) = ∅ := by
  rintro ⟨N, empty⟩
  apply no_eventually_nested h unbounded
  refine ⟨N+1, ?_⟩
  intro i hi p pm
  have hn := empty (i-1) (by omega)
  rw [show i-1+1=i by omega,show i-1+2=i+1 by omega] at hn
  have pd : p ∣ a (i+1) := by
    by_contra missing
    have mem : p ∈ newPrimes (a i) (a (i+1)) := Finset.mem_filter.mpr ⟨pm,missing⟩
    simpa [hn] using mem
  exact (Nat.prime_of_mem_primeFactors pm).mem_primeFactors pd (positive h _).ne'

end Lagged.Monotone
#print axioms Lagged.Monotone.no_eventually_empty
#print axioms Lagged.Monotone.no_eventually_nested
