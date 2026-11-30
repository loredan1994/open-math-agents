import FermatPiscitelli
import Binary

/-! The Fermat descent is Michael Piscitelli's Apache-2.0 formalization from
herakles-dev/erdos672-four-squares-lean, revision be8bcb6ddb9f8c3dc43e3535a34b0d4f3075c6ed. -/
namespace SquareAverages

theorem fermatFour_proved : FermatFour := by
  intro w x y z h₁ h₂
  by_contra h
  exact Erdos672.no_four_squares_in_ap w x y z (x^2-w^2) (by omega)
    (by omega) (by omega) (by omega)

theorem binary_unconditional {a : ℕ → ℤ} (good : Good 11 a) (A B : ℤ)
    (vals : ∀ i, a i = A ∨ a i = B) (n : ℕ) : a n = a 0 :=
  binary_constant fermatFour_proved good A B vals n

theorem periodic_unconditional {a : ℕ → ℤ} {d : ℕ} (hd : 0 < d)
    (per : ∀ n, a (n+d) = a n) (good : Good (cutoff d) a) (n : ℕ) : a n = a 0 :=
  periodic_constant fermatFour_proved hd per good n

#print axioms binary_unconditional
#print axioms periodic_unconditional
end SquareAverages
