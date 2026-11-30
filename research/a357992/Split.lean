import Window
import JointBirth
import Surj
namespace OMA.R_oeis_a357992_R2
open OMA.S_oeis_a357992 Lag357992

/-- Consecutive multiples at the first appearance of a prime: the prime
itself is a term within four more positions. -/
def H1 : Prop := ∀ (a : ℕ → ℕ), IsSeq a → ∀ n p : ℕ, p.Prime → 5 ≤ p →
    (∀ j ≤ n+2, ¬p ∣ a j) → p ∣ a (n+3) → p ∣ a (n+4) →
    ∃ k ≤ n+7, a k = p

/-- The isolated first appearance through a composite selector. Every
smaller competing positive multiple of a proper prime divisor of that
selector has already appeared by the next decision. -/
def H2 : Prop := ∀ (a : ℕ → ℕ) (h : IsSeq a) (n p : ℕ), p.Prime → 5 ≤ p →
    (∀ j ≤ n+2, ¬p ∣ a j) → p ∣ a (n+3) → ¬p ∣ a (n+4) →
    newPrimes (a (n+1)) (a (n+2)) = ∅ → ¬(rad (a (n+1))).Prime →
    ∀ s, s.Prime → s ∣ rad (a (n+1)) → s ≠ rad (a (n+1)) →
    ¬s ∣ a (n+4) → ∀ v, 0 < v → v < p → s ∣ v → ∃ k ≤ n+4, a k = v

theorem included {a : ℕ → ℕ} (h : IsSeq a) (m : ℕ) (hm : 0 < m) : ∃ i, a i = m := by
  by_cases one : m = 1
  · exact ⟨0,h.1.trans one.symm⟩
  have hp := Nat.minFac_prime one
  obtain ⟨T,hT⟩ := eventually_above h m
  obtain ⟨n,hn,mem⟩ := recurrent h hp T
  by_contra! missing
  have bound := (h.2.2.2 n).2 (show Admissible a n m from
    ⟨hm,fun k _ => missing k,Or.inl ⟨m.minFac,mem,Nat.minFac_dvd m⟩⟩)
  have above := hT (n+3) (by omega)
  omega

theorem small_order {a : ℕ → ℕ} (h : IsSeq a) {i j : ℕ}
    (pi : (a i).Prime) (lt : a i < a j) (sm : a i < 5) : i < j := by
  have lo := pi.two_le
  have ne4 : a i ≠ 4 := by rintro he; rw [he] at pi; exact (by decide : ¬Nat.Prime 4) pi
  have ne0 : j ≠ 0 := by rintro rfl; simp [h.1] at lt; omega
  rcases (show a i = 2 ∨ a i = 3 by omega) with he|he
  · have ei := seq_injective h (he.trans h.2.1.symm)
    have ne : j ≠ 1 := by rintro rfl; rw [h.2.1] at lt; omega
    omega
  · have ei := seq_injective h (he.trans h.2.2.1.symm)
    have ne1 : j ≠ 1 := by rintro rfl; rw [h.2.1] at lt; omega
    have ne2 : j ≠ 2 := by rintro rfl; rw [h.2.2.1] at lt; omega
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357992.main := by
  intro jointBound isolated a h
  refine ⟨included h,?_⟩
  intro i j pi pj lt
  by_cases big : 5 ≤ a i
  swap
  · exact small_order h pi lt (by omega)
  let b := birth h (a i) pi
  have div := birth_div h (a i) pi
  have bn : 3 ≤ b := by
    by_contra! sm
    have bd := Nat.le_of_dvd (pos_term h b) div
    interval_cases b <;> simp [h.1,h.2.1,h.2.2.1] at bd <;> omega
  obtain ⟨n,bn⟩ : ∃ n, b = n+3 := ⟨b-3,by omega⟩
  change birth h (a i) pi = n+3 at bn
  rw [bn] at div
  have fresh : ∀ k ≤ n+2, ¬a i ∣ a k := by
    intro k hk dk
    have := birth_le h pi dk
    omega
  apply before_larger_of_window h pi pj lt (by omega) rfl rfl
  by_cases adj : a i ∣ a (n+4)
  · obtain ⟨k,bk,ek⟩ := jointBound a h n (a i) pi big fresh div adj
    obtain ⟨shape,_,_⟩ := joint_second_form h pi fresh div adj
    have eq := seq_injective h ek
    refine Or.inr ⟨by omega,?_⟩
    rw [bn]
    exact no_larger_in_second_carrier h pi pj lt bn shape
  · have hit : a (n+5) = a i := by
      by_cases prime : (sel a h n).Prime
      · exact prime_selector_birth h pi fresh div prime adj
      rcases birth_two_or_competitor h pi fresh div adj with done|⟨below,s,hs,d1,nd,d2,ne⟩
      · exact done
      obtain ⟨empty,radical⟩ : newPrimes (a (n+1)) (a (n+2)) = ∅ ∧
          sel a h n = rad (a (n+1)) := by
        rcases (sel_spec h n).2.2.2.2 with mem|fallback
        · exact False.elim (prime (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp mem).1))
        · exact fallback
      rw [radical] at prime d1 ne
      obtain ⟨k,hk,eq⟩ := isolated a h n (a i) pi big fresh div adj empty prime s hs d1 ne nd
        (a (n+5)) (pos_term h _) below d2
      exact False.elim (earlier_ne h (by omega : k<n+5) eq)
    have eq := seq_injective h hit
    exact Or.inl (by omega)
end OMA.R_oeis_a357992_R2
#print axioms OMA.R_oeis_a357992_R2.main
