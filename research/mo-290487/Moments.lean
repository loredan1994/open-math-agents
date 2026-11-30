import Statement
import Mathlib.Tactic

namespace Vincular

/-- The coefficient of the top remaining fiber in the binomial transform is one. -/
theorem recover_fibers (n : ℕ) (f g : ℕ → ℕ)
    (h : ∀ j ≤ n, (∑ t ∈ Finset.range (n+1), f t * t.choose j) =
      ∑ t ∈ Finset.range (n+1), g t * t.choose j) :
    ∀ t ≤ n, f t = g t := by
  intro t ht
  suffices aux : ∀ d ≤ n, f (n-d) = g (n-d) by
    simpa [Nat.sub_sub_self ht] using aux (n-t) (Nat.sub_le _ _)
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    let j := n-d
    have hj : j ≤ n := Nat.sub_le _ _
    have hjm : j ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
    have rest : (∑ t ∈ (Finset.range (n+1)).erase j, f t * t.choose j) =
        ∑ t ∈ (Finset.range (n+1)).erase j, g t * t.choose j := by
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨hne, hk'⟩ := Finset.mem_erase.mp hk
      have hkbound := Finset.mem_range.mp hk'
      by_cases hlt : k < j
      · simp [Nat.choose_eq_zero_of_lt hlt]
      · have hs : n-k < d := by dsimp [j] at *; omega
        have he := ih (n-k) hs (Nat.sub_le _ _)
        rw [show n-(n-k) = k by omega] at he
        rw [he]
    have eq := h j hj
    rw [← Finset.sum_erase_add _ _ hjm, ← Finset.sum_erase_add _ _ hjm] at eq
    simpa [rest] using eq
end Vincular
