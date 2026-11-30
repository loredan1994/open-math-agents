# FindStat's anchored patterns on permutations

Lean 4.33.1 verifies the first conjecture in [FindStat's MathOverflow question](https://mathoverflow.net/questions/290487) for every permutation size. FindStat reported numerical evidence through size eight and asked for a bijection. The proof uses an explicit bijection. The declaration `OMA.mo_290487_unrefined` has type `type_of% (@OMA.S_mo_290487.main).1`, taken from [SantaDemolisher's merged formalization](https://github.com/lefttosolve2/open-math-agents/pull/116978). The independent local recheck uses only `propext`, `Classical.choice` and `Quot.sound`.

With one-based entries, a permutation starting with an ascent from a to b has n−b anchored triples. On the transformed side the count equals the number of positions strictly between a 2 and a later 1 in the original permutation. The proof constructs an invertible relabeling followed by inversion that takes one count to the other.

The single-file proof is in `Standalone/Unrefined.lean`. To replay, make Lean 4.33.1 and the pinned Mathlib available, set `OMA_FC` to the pinned formal-conjectures checkout, and run `zsh replay.zsh`. The replay first compiles an exact copy of the merged statement. Its catalogue placeholder remains in that imported module. The separate proof and its axiom audit use only the definitions.

The catalogue also asks for a four-statistic refinement. `CONSTRUCTION.md` gives the argument by marking successions. The modular Lean files contain checked components of that argument. The full four-statistic proof is still in progress. The research branch records local verification and carries no upstream verdict.
