import Statement
namespace HannaSomos.Common

theorem positive {n : ℕ} {S : ℕ → ℚ} (hn : 8 ≤ n) (init : ∀ i, i < n → S i = 1)
    (rec : ∀ m, n ≤ m → S m = (∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n))
    (m : ℕ) : 0 < S m :=  by
  induction m using Nat.strong_induction_on with
  | h m ih  =>
    by_cases hm : m < n
    · rw [init m hm]; norm_num
    · rw [rec m (by omega)]
      apply div_pos _ (ih _ (by omega))
      apply Finset.sum_pos
      · intro j hj
        obtain ⟨hj₁,hj₂⟩ :=  Finset.mem_Icc.mp hj
        exact mul_pos (ih _ (by omega)) (ih _ (by omega))
      · exact ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩

theorem integral_before {n : ℕ} {S : ℕ → ℚ} (hn : 8 ≤ n) (init : ∀ i, i < n → S i = 1)
    (rec : ∀ m, n ≤ m → S m = (∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n))
    (m : ℕ) (hm : m < 2*n) : ∃ z : ℤ, S m = z :=  by
  let A :=  (Int.castRingHom ℚ).range
  have mem (i : ℕ) (hi : i < 2*n) : S i∈A :=  by
    induction i using Nat.strong_induction_on with
    | h i ih  =>
      by_cases hlt : i < n
      · rw [init i hlt]; exact A.one_mem
      · rw [rec i (by omega), init (i-n) (by omega),div_one]
        apply A.sum_mem
        intro j hj
        obtain ⟨lo,up⟩ :=  Finset.mem_Icc.mp hj
        exact A.mul_mem (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))
  obtain ⟨z,hz⟩ :=  mem m hm
  exact ⟨z,hz.symm⟩
#print axioms positive
#print axioms integral_before
end HannaSomos.Common
