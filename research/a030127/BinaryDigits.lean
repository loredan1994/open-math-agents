import EvenFamily

namespace HannaSomos.BinaryDigits

theorem count_false (k : ℕ) : ParityZeros.zeroDigits k = k.bits.count false := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k<2
    · interval_cases k <;> simp [ParityZeros.zeroDigits]
    let a := k/2
    have pos : 0<a := by dsimp [a]; omega
    have prev := ih a (by dsimp [a]; omega)
    have pair := ParityZeros.zero_children a pos
    rcases (show k=2*a ∨ k=2*a+1 by dsimp [a]; omega) with he|he
    · rw [he,pair.1,Nat.bit0_bits a (by omega),prev]
      simp
    · rw [he,pair.2,Nat.bit1_bits,prev]
      simp

#print axioms count_false
end HannaSomos.BinaryDigits
