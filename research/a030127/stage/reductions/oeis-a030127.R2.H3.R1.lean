import OMAReductions.R_oeis_a030127_R2

/-! Paul D. Hanna's conjecture, formalized by Robertboy18.
H1 is the exact residue of the first numerator for all orders 16k (k ≥ 2).
Together with ordinarybob's denominator tests this leaves H2, the simultaneous
integrality obstruction outside the newly detected orders. -/
namespace OMA.R_oeis_a030127_R2_H3_R1

def H1 : Prop := ∀ n k : ℕ, 2 ≤ k → n=16*k → ∀ S : ℕ → ℚ, (∀ i, i < n → S i=1) →
  (∀ m, n ≤ m → S m=(∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n)) → ∃ A : ℤ, S (2*n)*(8*(k:ℚ))=(A:ℚ) ∧ (A:ZMod 8)=4*((k-1).bits.count false : ZMod 8)

def H2 : Prop := ∀ n : ℕ, 8 ≤ n → ¬12 ∣ n → n%6≠5 →
  (¬ ∃ k : ℕ, 2 ≤ k ∧ n=16*k ∧ Odd ((k-1).bits.count false)) →
  ∀ S : ℕ → ℚ, (∀ i, i < n → S i=1) → (∀ m, n ≤ m → S m=(∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n)) →
    ¬((∃ a : ℤ, S (2*n)=a) ∧ (∃ b : ℤ, S (2*n+1)=b))

theorem main : H1 → H2 → OMA.R_oeis_a030127_R2.H3 := by
  intro first rest n hn h12 h5 S init rec
  by_cases check : ∃ k : ℕ, 2 ≤ k ∧ n=16*k ∧ Odd ((k-1).bits.count false)
  · obtain ⟨k,hk,he,⟨p,hp⟩⟩ := check
    obtain ⟨A,hA,modA⟩ := first n k hk he S init rec
    rintro ⟨⟨a,ha⟩,_⟩
    rw [ha] at hA
    have hint : a*(8*(k:ℤ))=A := by exact_mod_cast hA
    rw [← hint,hp] at modA
    push_cast at modA
    have eight : (8:ZMod 8)=0 := by decide
    have rhs : 4*((2:ZMod 8)*p+1)=4 := by linear_combination (p:ZMod 8)*eight
    rw [rhs,eight,zero_mul,mul_zero] at modA
    revert modA
    decide
  · exact rest n hn h12 h5 check S init rec
end OMA.R_oeis_a030127_R2_H3_R1
