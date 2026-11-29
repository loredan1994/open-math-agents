# Six finite counts for Hardin’s nine-window grids

The registered problem is [A146126, reduction R1, hypothesis H2](https://lefttosolve.com/p/oeis-a146126.R1.H2). It asks for the numbers of valid square boards of widths 13 through 18. R. H. Hardin introduced the sequence, Václav Kotěšovec gave its empirical quartic and Colin Barker conjectured the recurrence. The registered statement is by @VashaTS. This work builds on [@Mapika’s merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/53393) and [their written counting argument](https://github.com/Mapika/open-math-agents/tree/6623b45d87044837635cdaaac5919bac710692d3/research/nine-windows-sum-five).

The Lean theorem `GridBoardCoefficient.count_eq_fiber` identifies the registered count at every width from 13 onward with the size of one finite family. `GridBoardCoefficient.gridRecurrence` proves the recurrence for each smaller coefficient. Its proof counts families with one marked placement. A connected chain of three conflicting placements exceeds at least one window capacity, even if two placements coincide. The geometric proof is `GridWindowMultiplicity.linkedTripleTooLarge`.

The C++ implementation independently reproduces the six terms. The direct row-mask program and the component program agree at width 10. To replay the Lean work, build the merged dependency `OMAReductions.R_oeis_a146126_R1` in the desk’s pinned environment, then run `lake env bash /absolute/path/to/this/directory/replay.sh` from that environment.

A full solution still needs a kernel-certified evaluation of the six finite counts. The accompanying numerical programs provide test values for that work.

Upstream review is open on [PR #125310](https://github.com/lefttosolve2/open-math-agents/pull/125310). It registers the geometry lemma as one step and the six numerical evaluations as a second step. The standalone ordinary-checker submission for the geometry is included as `MarkedFamilyStep.lean`. The signed histogram now has an exact Lean construction and a proof that it represents all singleton and conflicting-pair terms. The packed arithmetic proof validates all nine coordinates.
