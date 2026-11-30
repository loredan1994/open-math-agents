import ExplicitCutoff
import FiniteCriterion
namespace PrimeGap378233
open OMA.S_oeis_a378233

/-- A fully specified finite horizon for the prime-coverage-and-order
obligation. It is far too large to evaluate with this bound. -/
def primeHorizon := 16*explicitCutoff^2+1

theorem explicit_release {p q k : ℕ} (high : explicitCutoff ≤ q)
    (hp : p.Prime) (hq : q.Prime) (pq : p < q) (neighbors : ∀ s, s.Prime → s < q → s ≤ p)
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j) (hit : q ∣ a (k+3)) :
    (∀ i, 0 < i → i ≤ k+3 → a i ≠ p) ∧ a (k+4)=p :=
  release_at hp hq (explicit_cutoff_large high) pq neighbors fresh hit (explicit_count_contradiction high)

theorem H3_iff_explicit_prefix : OMA.R_oeis_a378233_R1.H3 ↔ PrimePrefix primeHorizon := by
  classical
  let B := explicitCutoff
  have base : 19 ≤ B := le_trans (by decide : 19 ≤ 65536^6) (explicit_cutoff_large le_rfl)
  obtain ⟨P,hP,BP,Pcap⟩ := Nat.exists_prime_lt_and_le_two_mul B (by omega)
  have nx : ∃ q, P < q ∧ q.Prime := by
    obtain ⟨q,b,prime⟩ := Nat.exists_infinite_primes (P+1)
    exact ⟨q,b,prime⟩
  let q := Nat.find nx
  obtain ⟨Pq,hq⟩ := Nat.find_spec nx
  change P < q at Pq
  change q.Prime at hq
  have small : ∀ s, s.Prime → s < q → s ≤ P := fun s sp sq =>
    le_of_not_gt (fun Ps => Nat.find_min nx sq ⟨Ps,sp⟩)
  have qcap : q ≤ 2*P := by
    obtain ⟨r,rp,Pr,r2⟩ := Nat.exists_prime_lt_and_le_two_mul P hP.ne_zero
    exact (Nat.find_min' nx ⟨Pr,rp⟩).trans r2
  obtain ⟨i,ip,ib,dv⟩ := factor_by_square hq
  have ex : ∃ i, 0 < i ∧ q ∣ a i := ⟨i,ip,dv⟩
  let t := Nat.find ex
  obtain ⟨pos,hit⟩ := Nat.find_spec ex
  change 0 < t at pos
  change q ∣ a t at hit
  have cap : t ≤ q*q := (Nat.find_min' ex ⟨ip,dv⟩).trans ib
  have three : 3 ≤ t := by
    by_contra! low
    have lb := Nat.le_of_dvd (all_pos _ pos) hit
    rcases (show t=1 ∨ t=2 by omega) with e|e <;> rw [e] at lb <;> simp only [a_one,a_two] at lb <;> omega
  obtain ⟨k,ek⟩ : ∃ k,t=k+3 := ⟨t-3,by omega⟩
  have fresh : ∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j := fun j jp b d =>
    Nat.find_min ex (show j < t by omega) ⟨jp,d⟩
  have eq := (explicit_release (show B ≤ q by omega) hP hq Pq small fresh (ek ▸ hit)).2
  have q4 : q ≤ 4*B := by omega
  have lim : q*q ≤ 16*B^2 := by
    calc
      q*q ≤ (4*B)*(4*B) := Nat.mul_le_mul q4 q4
      _ = 16*B^2 := by ring
  have deadline : k+4 ≤ primeHorizon := by change k+4 ≤ 16*B^2+1; omega
  exact H3_iff_prefix_of_milestone BP.le hP ⟨k+4,by omega,deadline,eq⟩ (ordered_from_release base explicit_release)

end PrimeGap378233
#print axioms PrimeGap378233.H3_iff_explicit_prefix
