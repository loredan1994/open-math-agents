import OrderObstruction
import Mathlib.NumberTheory.Bertrand
namespace PrimeGap378233
open OMA.S_oeis_a378233

theorem missing_cofactor {p q k : ℕ} (hp : p.Prime) (short : q < 2*p)
    (cap : a (k+3) ≤ pick k*q) (miss : ∀ j, 0 < j → j ≤ k+3 → a j ≠ p)
    (hit : p ∣ a (k+3)) : pick k ≠ p ∧ a (k+3)=pick k*p := by
  obtain ⟨prime,spec⟩ := output_spec k
  by_cases same : pick k=p
  · have unused : p ∉ terms k := by
      intro mem
      obtain ⟨j,jp,b,eq⟩ := history_index mem
      exact miss j jp (by omega) eq
    have top := spec.2 (show p ∈ _ from ⟨hp.pos,unused,same ▸ dvd_refl _⟩)
    exact False.elim (miss (k+3) (by omega) le_rfl (le_antisymm top (Nat.le_of_dvd (all_pos _ (by omega)) hit)))
  · refine ⟨same,?_⟩
    obtain ⟨m,em⟩ := spec.1.2.2
    have mp : 0 < m := Nat.pos_of_mul_pos_left (lt_of_lt_of_eq (all_pos _ (by omega)) em)
    have bound := Nat.le_of_mul_le_mul_left (em ▸ cap) prime.pos
    have div := (hp.dvd_mul.mp (em ▸ hit)).resolve_left (fun d => same ((Nat.prime_dvd_prime_iff_eq hp prime).mp d).symm)
    obtain ⟨s,es⟩ := div
    have one : s=1 := by
      by_contra no
      have two : 2 ≤ s := by rcases Nat.eq_zero_or_pos s with rfl|pos <;> simp_all <;> omega
      have low := Nat.mul_le_mul_left p two
      rw [mul_comm p 2] at low
      omega
    simp_all

theorem skipped_interval_divides {p r k : ℕ} (hp : p.Prime) (hr : r.Prime)
    (lt : r < p) (upper : pick k < r) (hit : p ∣ a (k+1)*a (k+2)) :
    r ∣ a (k+1)*a (k+2) := by
  by_contra no
  exact upper.not_ge (missing_le_thePrime (Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega)))
    hr hp lt hit no)

theorem flank_conditions {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (big : 19 ≤ q) (pq : p < q) (neighbors : ∀ s, s.Prime → s < q → s ≤ p)
    (fresh : ∀ j, 0 < j → j ≤ k+3 → ¬q ∣ a j) (born : q ∣ a (k+4))
    (missing : ∀ j, 0 < j → j ≤ k+5 → a j ≠ p)
    (left : p ∣ a (k+3)) (right : p ∣ a (k+5)) :
    a (k+3)=pick k*p ∧ a (k+4)=pick (k+1)*q ∧ a (k+5)=pick (k+2)*p ∧
    pick k ≠ pick (k+1) ∧ pick k ≠ pick (k+2) ∧ pick (k+1) ≠ pick (k+2) ∧
    (∀ r, r.Prime → pick (k+2) < r → r < p → r=pick k ∨ r=pick (k+1)) ∧
    (∀ r, r.Prime → pick (k+1) < r → r < p → r ≠ pick k → r ∣ a (k+2)) := by
  obtain ⟨s,sp,ps,cap⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have qs : q ≤ s := by by_contra! low; exact ps.not_ge (neighbors _ sp low)
  have short : q < 2*p := by
    have ne : s ≠ 2*p := by
      intro eq
      have two : 2 ∣ s := eq ▸ dvd_mul_right _ _
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two sp).mp two
      have := hp.two_le
      omega
    omega
  have follow := following_bound hq big fresh born
  have c := (missing_cofactor hp short (before_value hq (fun j pos b => fresh j pos (by omega)))
    (fun j pos b => missing j pos (by omega)) left).2
  have d := semiprime_birth_from_nineteen hq big fresh born
  have e := (missing_cofactor hp short follow.2 (fun j pos b => missing j pos (by omega)) right).2
  have skip (n : ℕ) : ¬pick n ∣ a (n+1)*a (n+2) :=
    (thePrime_spec (Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega)))).2
  have dc : pick k ∣ a (k+3) := (output_spec k).2.1.2.2
  have dd : pick (k+1) ∣ a (k+4) := (output_spec (k+1)).2.1.2.2
  refine ⟨c,d,e,fun eq => skip (k+1) (eq ▸ dvd_mul_of_dvd_right dc _),
    fun eq => skip (k+2) (eq ▸ dvd_mul_of_dvd_left dc _),
    fun eq => skip (k+2) (eq ▸ dvd_mul_of_dvd_right dd _),?_,?_⟩
  · intro r rp er low
    have dv := skipped_interval_divides hq rp (low.trans pq) er (dvd_mul_of_dvd_right born _)
    rcases rp.dvd_mul.mp dv with rc|rd
    · rw [c] at rc
      exact Or.inl ((Nat.prime_dvd_prime_iff_eq rp (output_spec k).1).mp
        ((rp.dvd_mul.mp rc).resolve_right (fun x => low.ne ((Nat.prime_dvd_prime_iff_eq rp hp).mp x))))
    · rw [d] at rd
      exact Or.inr ((Nat.prime_dvd_prime_iff_eq rp (output_spec (k+1)).1).mp
        ((rp.dvd_mul.mp rd).resolve_right (fun x => (low.trans pq).ne ((Nat.prime_dvd_prime_iff_eq rp hq).mp x))))
  · intro r rp dr low ne
    have dv := skipped_interval_divides hp rp low dr (dvd_mul_of_dvd_right left _)
    apply (rp.dvd_mul.mp dv).resolve_right
    rw [c]
    exact fun divisor => (rp.dvd_mul.mp divisor).elim
      (fun g => ne ((Nat.prime_dvd_prime_iff_eq rp (output_spec k).1).mp g))
      (fun g => low.ne ((Nat.prime_dvd_prime_iff_eq rp hp).mp g))

end PrimeGap378233
#print axioms PrimeGap378233.flank_conditions
