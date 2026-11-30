# Hanna's first noninteger for orders divisible by 12

For every positive multiple n of 12 the first nonintegral term of the standard order-n Somos sequence has zero-based index 2n. The recurrence and initial values are those in the catalogue formalization of [OEIS A030127](https://oeis.org/A030127). Lean 4.33.1 checked `HannaSomos.Obstruction.first_of_twelve_dvd` with only propext, Classical.choice and Quot.sound.

The divisors through index 2n−1 are initial ones, so all earlier terms are integers. If the term at index 2n were integral too, reduction of the multiplied recurrences modulo three would give a sequence through index 2n. In the early part of the second block the residues alternate between zero and minus one. The two final recurrences shifted by one place force the remaining boundary residue to be both zero and minus one.

Paul D. Hanna posed the sharper two-index conjecture. Robertboy18 contributed the Lean statement. Hernandez Juan's [all-orders theorem](https://hexagonmath.org/pdf/2611.00597v1) proves eventual nonintegrality and a wider upper bound. Our result identifies the exact index for this infinite family. The full two-index conjecture is still open.

With the pinned Lean and Mathlib on PATH, run `OMA_FC=/path/to/formal-conjectures zsh replay.zsh` to reproduce the local check.

For every order with half-order h = floor(n/2) divisible by three, `HannaSomos.Denominator.first_numerator` finds the residue of the integer h·S(2n). It is −1 modulo three if 12 divides n, and zero otherwise. Thus for the orders congruent to 1, 6, or 7 modulo 12 a factor of three cancels: (h/3)·S(2n) is an integer. This leaves open whether further factors cancel.

For even half-order, `HannaSomos.Parity.even_rational_numerator` proves that the first numerator is even. The parity profile through index 2n−1 has its unique even entry at n. For odd order n=2h+1 with h congruent to two modulo three, `HannaSomos.Second.odd_second_obstruction` shows that an integral sequence satisfying the multiplied recurrences through index 2n+1 must have S(2n−1) congruent to zero modulo three. This last Lean lemma works over ZMod 3. It refines ordinarybob's second-denominator test.

The bridge to the exact catalogue recurrence is `HannaSomos.Second.odd_second_rational`. For n=2h+1 with h at least four and h congruent to two modulo three, simultaneous integrality of S(2n) and S(2n+1) implies that three divides the integer S(2n−1). Whenever this previous term is nonzero modulo three, `odd_second_conclusion` proves Hanna's two-index assertion for that order.
