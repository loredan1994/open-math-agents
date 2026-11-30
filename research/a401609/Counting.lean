import OMAStatements.S_oeis_a401609

namespace Rocchelli
open OMA.S_oeis_a401609
/-- Eligible denominators with a prime candidate. Natural subtraction is
harmless because every prime is strictly positive. -/
noncomputable def winning (n : ℕ) : Finset ℕ :=
  (Finset.range (prime n)).filter fun d => d ∣ P n ∧ (P n / d - d).Prime

private theorem nonzero_prod (n : ℕ) : P n ≠ 0 := by
  unfold P
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact (Nat.prime_nth_prime i).ne_zero

/-- The difference strictly decreases between any two positive denominators
when the larger one still gives a positive natural-number difference. -/
private theorem decrease {N d e : ℕ} (hd : 0 < d) (h : d < e) (pos : e < N/e) :
    N/e-e < N/d-d := by
  have le : N/e ≤ N/d := Nat.div_le_div_left h.le hd
  omega

theorem exact_count (n : ℕ) : a n = (winning n).card := by
  let f := fun d : ℕ => P n / d - d
  have heq : {r : ℕ | r.Prime ∧ ∃ d : ℕ, d ∣ P n ∧ d < prime n ∧
      (r : ℤ) = ((P n / d : ℕ) : ℤ) - (d : ℤ)} =
      ↑((winning n).image f) := by
    ext r
    constructor
    · rintro ⟨hp,d,dvd,bound,eq⟩
      have pos := hp.pos
      have fr : f d=r := by dsimp [f];omega
      apply Finset.mem_image.mpr
      exact ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr bound,dvd,(show (f d).Prime by rwa [fr])⟩,fr⟩
    · rintro hr
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨bound,dvd,pr⟩ := Finset.mem_filter.mp hd
      refine ⟨pr,d,dvd,Finset.mem_range.mp bound,?_⟩
      dsimp [f]
      have := pr.pos
      omega
  unfold a
  rw [heq, Set.ncard_coe_finset]
  apply Finset.card_image_of_injOn
  intro d hd e he eq
  obtain ⟨_,dD,hD⟩ := Finset.mem_filter.mp hd
  obtain ⟨_,eD,hE⟩ := Finset.mem_filter.mp he
  have pd : 0 < d := Nat.pos_of_dvd_of_pos dD (Nat.pos_of_ne_zero (nonzero_prod n))
  have pe : 0 < e := Nat.pos_of_dvd_of_pos eD (Nat.pos_of_ne_zero (nonzero_prod n))
  have hdp := hD.pos
  have hep := hE.pos
  dsimp [f] at eq
  rcases lt_trichotomy d e with h|h|h
  · have := decrease pd h (by omega : e < P n/e); omega
  · exact h
  · have := decrease pe h (by omega : d < P n/d); omega
#print axioms exact_count
end Rocchelli
