import RadicalHistory
import Release
namespace Lag357992
open OMA.S_oeis_a357992
/-- A semiprime carrying a missing p releases p two steps later if the
intervening term lacks p. No assumption about the first occurrence of a
p-divisible term is needed. -/
theorem isolated_semiprime {a : ℕ → ℕ} (h : IsSeq a) {n p s : ℕ}
    (hp : p.Prime) (hs : s.Prime) (x : a (n+3) = s*p)
    (missing : ∀ j ≤ n+2, a j ≠ p) (drop : ¬p ∣ a (n+4)) : a (n+5)=p := by
  have pick := semiprime_selector h hs hp x missing
  have leg := (sel_spec h n).2.2.2.2
  rw [pick] at leg
  apply emit_after_prime_carrier h hp hs leg x drop
  intro i hi eq
  rcases (show i≤n+2 ∨ i=n+3 ∨ i=n+4 by omega) with early|rfl|rfl
  · exact missing i early eq
  · have larger : p<s*p := by simpa using Nat.mul_lt_mul_of_pos_right hs.one_lt hp.pos
    omega
  · exact drop (eq ▸ dvd_refl _)
end Lag357992
#print axioms Lag357992.isolated_semiprime
