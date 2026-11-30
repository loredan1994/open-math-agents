import OMAStatements.S_oeis_a357992
import Mathlib.Tactic
namespace Lag357992
open OMA.S_oeis_a357992

/-- If all late values are multiples of p, any earlier value coprime to p
in the sense of nondivisibility is bounded by the sum of the finite prefix. -/
theorem nested_of_eventual_dvd {a : ℕ → ℕ} (ha : IsSeq a) {p : ℕ} (hp : p.Prime)
    (allbig : ∀ K : ℕ, ∃ T, ∀ i ≥ T, K < a i)
    (starts : ∃ N : ℕ, ∀ i ≥ N, p ∣ a i) :
    ∃ T : ℕ, ∀ n ≥ T, newPrimes (a (n+1)) (a (n+2)) = ∅ := by
  classical
  obtain ⟨N,hN⟩ := starts
  let B := ∑ j ∈ Finset.range N, a j
  have bounded {i : ℕ} (h : ¬p ∣ a i) : a i ≤ B := by
    have hi : i < N := by by_contra! hn; exact h (hN i hn)
    exact Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
  let u := p*(B+1)+1
  have hu : ¬p ∣ u := by
    intro hd
    have h : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_right p (B+1))).mpr hd
    exact hp.not_dvd_one h
  obtain ⟨T,hT⟩ := allbig (B*u)
  refine ⟨max T N, fun n hn => ?_⟩
  by_contra h
  obtain ⟨h0,h1,h2,rule⟩ := ha
  have step := rule n
  obtain ⟨pos, novel, ⟨r,hr,hd⟩ | ⟨empty,_⟩⟩ := step.1
  swap
  · exact h empty
  have hr' := Finset.mem_filter.mp hr
  have hrp := Nat.prime_of_mem_primeFactors hr'.1
  have diff : r ≠ p := by rintro rfl; exact hr'.2 (hN (n+2) (by omega))
  have nd : ¬p ∣ r := fun d => diff ((Nat.prime_dvd_prime_iff_eq hp hrp).mp d).symm
  have le_of_novel {v : ℕ} (hv : 0<v) (dv : r ∣ v) (nv : ∀ i ≤ n+2, a i ≠ v) :
      a (n+3) ≤ v := step.2 ⟨hv,nv,Or.inl ⟨r,hr,dv⟩⟩
  have rb : r ≤ B := by
    by_contra! hlarge
    have hh := le_of_novel hrp.pos (dvd_refl r) (by
      intro i hi e
      have := bounded (i:=i) (by simpa [e] using nd)
      omega)
    have eq := Nat.le_antisymm hh (Nat.le_of_dvd pos hd)
    exact nd (eq ▸ hN (n+3) (by omega))
  have vnd : ¬ p ∣ r*u := fun hdiv => (hp.dvd_mul.mp hdiv).elim nd hu
  have vbig : B < r*u := by
    have hpu := hp.pos
    have ru := Nat.le_mul_of_pos_left u hrp.pos
    dsimp [u] at *
    nlinarith
  have vpos : 0 < r*u := by omega
  have small := le_of_novel vpos (dvd_mul_right r u) (by
    intro i hi e
    have := bounded (i:=i) (by simpa [e] using vnd)
    omega)
  have ub := Nat.mul_le_mul_right u rb
  have lb := hT (n+3) (by omega)
  omega

/-- Recurrent multiples plus failure of recurrent losses forces a divisible tail. -/
theorem drops_of_mixed {a : ℕ → ℕ} {p : ℕ}
    (hits : ∀ N : ℕ, ∃ i ≥ N, p ∣ a i)
    (misses : ¬ ∃ N : ℕ, ∀ i ≥ N, p ∣ a i) :
    ∀ N : ℕ, ∃ i ≥ N, p ∣ a i ∧ ¬p ∣ a (i+1) := by
  intro N
  by_contra! h
  obtain ⟨i,hi,hd⟩ := hits N
  apply misses
  refine ⟨i,fun j hj => ?_⟩
  induction j, hj using Nat.le_induction with
  | base => exact hd
  | succ k hk ih => exact h k (by omega) ih
end Lag357992
#print axioms Lag357992.nested_of_eventual_dvd
#print axioms Lag357992.drops_of_mixed
