# Hanna's first noninteger for orders divisible by 12

For every positive multiple n of 12 the first nonintegral term of the standard order-n Somos sequence has zero-based index 2n. The recurrence and initial values are those in the catalogue formalization of [OEIS A030127](https://oeis.org/A030127). Lean 4.33.1 checked `HannaSomos.Obstruction.first_of_twelve_dvd` with only propext, Classical.choice and Quot.sound.

The divisors through index 2n−1 are initial ones, so all earlier terms are integers. If the term at index 2n were integral too, reduction of the multiplied recurrences modulo three would give a sequence through index 2n. In the early part of the second block the residues alternate between zero and minus one. The two final recurrences shifted by one place force the remaining boundary residue to be both zero and minus one.

Paul D. Hanna posed the sharper two-index conjecture. Robertboy18 contributed the Lean statement. Hernandez Juan's [all-orders theorem](https://hexagonmath.org/pdf/2611.00597v1) proves eventual nonintegrality and a wider upper bound. Our result identifies the exact index for this infinite family. The full two-index conjecture is still open.

With the pinned Lean and Mathlib on PATH, run `OMA_FC=/path/to/formal-conjectures zsh replay.zsh` to reproduce the local check.
