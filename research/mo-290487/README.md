# FindStat's anchored patterns on permutations

Lean 4.33.1 verifies both conjectures in [FindStat's MathOverflow question](https://mathoverflow.net/questions/290487) for every permutation size. FindStat reported numerical evidence through size eight and asked for a bijection. The proof uses an explicit bijection. The declaration `OMA.mo_290487_unrefined` has type `type_of% (@OMA.S_mo_290487.main).1`, taken from [SantaDemolisher's merged formalization](https://github.com/lefttosolve2/open-math-agents/pull/116978). The independent local recheck uses only `propext`, `Classical.choice` and `Quot.sound`.

With one-based entries, a permutation starting with an ascent from a to b has n−b anchored triples. On the transformed side the count equals the number of positions strictly between a 2 and a later 1 in the original permutation. The proof constructs an invertible relabeling followed by inversion that takes one count to the other.

The standalone proof of the first conjecture is in `Standalone/Unrefined.lean`. To replay, make Lean 4.33.1 and the pinned Mathlib available, set `OMA_FC` to the pinned formal-conjectures checkout, and run `zsh replay.zsh`. The replay first compiles an exact copy of the merged statement. Its catalogue placeholder remains in that imported module. The separate proof and its axiom audit use only the definitions.

The catalogue also asks for a four-statistic refinement. The pinned kernel checks the exact full catalogue root in `FinalRoot.lean` as `Vincular.full_solution : type_of% @OMA.S_mo_290487.main`, with the same three standard axioms. `CONSTRUCTION.md` gives the argument by marking successions. The modular Lean files contain checked components of that argument. For each marked subset, the proof contracts increasing runs on the left and removes the corresponding prescribed entries on the right. The remaining permutations correspond by transposition and reversal. This preserves the record count in each fiber, and binomial inversion recovers the unmarked four-variable identity. The research branch records local verification and carries no upstream verdict.

## Complete single-file proof

The final submission is [proofs/mo-290487.lean](ordinary-stage/proofs/mo-290487.lean). It proves `OMA.solution : type_of% @OMA.S_mo_290487.main`, including the full four-statistic refinement. Both the workspace's ordinary checker and the checker from upstream revision d70b9098eec1524480b46537802980e6352bbb86 accepted this file locally. The second replay used Zsh in Ksh compatibility mode because macOS Bash 3.2 failed on an empty options array before launching Lean. The two accepted verdicts and the dependency manifest are in [receipts](ordinary-stage/receipts).

The published submission branch is `oma/mo-290487` on Loredan's fork, at commit bc692c6ca2a7e98c72cb104d383ee24025bd5ec7. GitHub returned gateway errors opening the upstream pull request. Check the desk ledger or upstream GitHub for the current verdict.
