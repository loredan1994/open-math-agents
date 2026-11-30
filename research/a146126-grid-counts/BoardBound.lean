import OMAReductions.R_oeis_a146126_R1

open private SquareWindows.validMask from OMAReductions.R_oeis_a146126_R1
namespace GridBoardBound

theorem binary_bound {n : ℕ} (hn : 4 ≤ n) : OMA.S_oeis_a146126.a n ≤ 2^(n*n) := by
  classical
  rw [SquareWindows.source_binary_count hn, Nat.card_eq_fintype_card]
  let S := Finset (Fin n × Fin n)
  have h := Fintype.card_le_of_injective (fun a : {s : S // SquareWindows.validMask s} => a.val)
    Subtype.val_injective
  simpa [S,Fintype.card_finset,Fintype.card_prod] using h

theorem target_bound {n : ℕ} (lo : 13 ≤ n) (hi : n ≤ 18) : OMA.S_oeis_a146126.a n ≤ 2^324 := by
  apply (binary_bound (by omega)).trans
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hi hi)

#print axioms target_bound
end GridBoardBound
