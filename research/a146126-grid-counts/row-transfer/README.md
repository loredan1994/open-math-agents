# Row counting for Hardin's A146126

For every nonnegative integer k, the Lean theorem `HardinRowBoundary.PackedCount.exact_grouped` identifies the catalogue sequence at width k + 4 with a finite row computation. Each board contributes exactly once. A state remembers the preceding row, the positions that still need an equal neighbour, three remaining window totals, and two signatures for the final two rows. Partial boards with the same state have the same possible continuations. The proof also verifies the bit operations, the candidate-row filters, and the use of a shared cache.

`RowTransfer.lean` is a standalone file importing Mathlib and the catalogue's registered reduction. In the pinned project, after building `OMAReductions.R_oeis_a146126_R1`, replay it with `lake env lean RowTransfer.lean`. The final command prints the theorem's axioms.

Credit goes to R. H. Hardin for the sequence, Mapika for the upstream binary-board reduction, and theSoenke for prior row-profile work. The accepted row-counting proofs of jleguina and ivillar informed the approach. [A146126 upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/53393) · [A210406](https://github.com/lefttosolve2/open-math-agents/pull/87963) · [A210100](https://github.com/lefttosolve2/open-math-agents/pull/74284) · [A208284](https://github.com/lefttosolve2/open-math-agents/pull/58751)

The standalone source also provides a second counting formula that joins two independently counted half-boards. It verifies the known full width-five value 235 as a numerical check. For widths 7–12 it verifies the subclass where the first row consumes all five cells in each window. Such a board consists of two independent nonempty rows and empty rows elsewhere. The resulting subclass counts are 1, 16, 64, 196, 484 and 1,024 respectively.

The general theorem supplies the counting method. A proof of a specific numerical value additionally requires kernel verification of the evaluation. A different modular proof already gives the exact six values at widths 13–18. [Six-width proof](../full/)
