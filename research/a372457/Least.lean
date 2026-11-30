import Ordinarybob
import Eventual

namespace Israel372457
open OMA.R_oeis_a372457_R2

/-- Use ordinarybob's seven-adic lift and six-prime classification (upstream
PR 138542) to transfer the polynomial S-part bound to the exact least value. -/
theorem least_seven {C n k : ℕ} (hC : SPartBound C) (hcut : C < 3^n)
    (hn : 1 < n) (hmin : IsLeast {k : ℕ | ∃ p : ℕ, Nat.Prime p ∧
      p^n ∣ k^2+k+1} k) : 7^n ∣ k^2+k+1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨r,hr,_,h7⟩ := roots_exist (prime := 7) (seed := 2) (correction := 4)
    (by decide) (by decide) (by decide) (by decide) i
  have small := (hmin.2 (show r ∈ _ from ⟨7, by decide, h7⟩)).trans_lt hr
  obtain ⟨p,hp,hd⟩ := hmin.1
  rcases List.mem_cons.mp (only_six_primes hn hp hd small) with rfl | other
  · exact hd
  · exact (excludes hC hcut small other hd).elim

/-- The exponents of all possible exceptions belong to an explicitly
described finite set as soon as an S-part constant is supplied. -/
theorem finite_exceptions (h : ∃ C, SPartBound C) :
    {n : ℕ | 1 < n ∧ ∃ k : ℕ, IsLeast {k : ℕ | ∃ p : ℕ, Nat.Prime p ∧
      p^n ∣ k^2+k+1} k ∧ ¬ 7^n ∣ k^2+k+1}.Finite := by
  obtain ⟨C,hC⟩ := h
  apply (Set.finite_Iic C).subset
  rintro n ⟨hn,k,hm,hbad⟩
  change n ≤ C
  by_contra! hlarge
  have hpow : n ≤ 3^n := by
    clear hn hm hbad hlarge
    induction n with
    | zero => simp
    | succ i hi =>
      rw [pow_succ]
      have : 0 < (3:ℕ)^i := by positivity
      omega
  exact hbad (least_seven hC (hlarge.trans_le hpow) hn hm)
end Israel372457
#print axioms Israel372457.least_seven
#print axioms Israel372457.finite_exceptions
