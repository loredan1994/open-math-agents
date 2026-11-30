# Hanna's first noninteger for orders divisible by 12

For every positive multiple n of 12 the first nonintegral term of the standard order-n Somos sequence has zero-based index 2n. The recurrence and initial values are those in the catalogue formalization of [OEIS A030127](https://oeis.org/A030127). Lean 4.33.1 checked `HannaSomos.Obstruction.first_of_twelve_dvd` with only propext, Classical.choice and Quot.sound.

The divisors through index 2n−1 are initial ones, so all earlier terms are integers. If the term at index 2n were integral too, reduction of the multiplied recurrences modulo three would give a sequence through index 2n. In the early part of the second block the residues alternate between zero and minus one. The two final recurrences shifted by one place force the remaining boundary residue to be both zero and minus one.

Paul D. Hanna posed the sharper two-index conjecture. Robertboy18 contributed the Lean statement. Hernandez Juan's [all-orders theorem](https://hexagonmath.org/pdf/2611.00597v1) proves eventual nonintegrality and a wider upper bound. Our result identifies the exact index for this infinite family. The full two-index conjecture is still open.

With the pinned Lean and Mathlib on PATH, run `OMA_FC=/path/to/formal-conjectures zsh replay.zsh` to reproduce the local check.

For every order with half-order h = floor(n/2) divisible by three, `HannaSomos.Denominator.first_numerator` finds the residue of the integer h·S(2n). It is −1 modulo three if 12 divides n, and zero otherwise. Thus for the orders congruent to 1, 6, or 7 modulo 12 a factor of three cancels: (h/3)·S(2n) is an integer. This leaves open whether further factors cancel.

For even half-order, `HannaSomos.Parity.even_rational_numerator` proves that the first numerator is even. The parity profile through index 2n−1 has its unique even entry at n. For odd order n=2h+1 with h congruent to two modulo three, `HannaSomos.Second.odd_second_obstruction` shows that an integral sequence satisfying the multiplied recurrences through index 2n+1 must have S(2n−1) congruent to zero modulo three. This last Lean lemma works over ZMod 3. It refines ordinarybob's second-denominator test.

The bridge to the exact catalogue recurrence is `HannaSomos.Second.odd_second_rational`. For n=2h+1 with h at least four and h congruent to two modulo three, simultaneous integrality of S(2n) and S(2n+1) implies that three divides the integer S(2n−1). Whenever this previous term is nonzero modulo three, `odd_second_conclusion` proves Hanna's two-index assertion for that order.

The missing residue condition has now been discharged for every n congruent to five modulo six. The first-block difference satisfies a dyadic recurrence over ZMod 3. Summing it with differences of the Thue–Morse sequence forces the terminal deviation to be zero or minus one. Thus S(2n−1) is 2 or 1 modulo three. This contradicts the second-denominator condition if both following terms are integral. The unconditional theorem is `HannaSomos.Second.five_mod_six`. It proves the exact two-index assertion for 11, 17, 23, 29 and every subsequent order in that progression.

The single-file ordinary reduction and the complete proofs of its proposed H1 and H2 are in stage, alongside their three local checker receipts. H3, covering orders outside the two families, is open. The modulo-eight calculation is developed in the subsequent modules.

For every order n=16k with k at least two, if the binary representation of k−1 has an odd number of zero digits, the first noninteger occurs exactly at 2n. The integer numerator at 2n is four times that zero count modulo eight. In particular, this proves the new infinite family n=112·2^r for all natural r. These orders have no factor of three. The declared rational theorems are `HannaSomos.EvenFamily.first_of_odd_zero_digits` and `HannaSomos.EvenFamily.first_at_twice`. The file even-family.log records their pinned kernel audit. This advances the remaining-orders hypothesis of PR 162219 while leaving the unrestricted conjecture open.

The proposed secondary reduction oeis-a030127.R2.H3.R1 and its H1 proof also pass the ordinary checker. H1 states the exact residue with Mathlib’s binary representation, `(k-1).bits.count false`. H2 is the remaining simultaneous-integrality obstruction. These files depend on upstream registration of R2 and then R2.H3.R1, respectively. Sources and individual checker receipts are in stage.
