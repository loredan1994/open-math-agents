# The two-dimensional Poincaré theorem in Lean

This collection proves that a Hausdorff surface modeled on the Euclidean plane and homotopy equivalent to the two-sphere is homeomorphic to the two-sphere. The theorem in `FullPoincare.lean` has exactly the type of `PoincareConjecture.poincare_conjecture.variants.dimension_two` from Google DeepMind’s Formal Conjectures. An additional type check resolves the catalogue declaration from the root namespace.

## Reproduce the proof

Use Git, Elan, Python 3 and patch. In the following commands, start in this directory in a checkout of the proof branch. The checkout must include its parent commit `31f05f59d63780006265a22057c1cb6de50719c9`. Keep the proof checkout while the verifier runs.

```sh
proof_dir="$PWD"
build_dir="$(mktemp -d)"
git clone https://github.com/mccorvie/classification-of-surfaces "$build_dir/surfaces"
git clone https://github.com/google-deepmind/formal-conjectures "$build_dir/formal-conjectures"
cd "$build_dir/formal-conjectures"
git checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
lake build FormalConjectures.Millennium.Poincare
lake env python3 "$proof_dir/verify.py" "$build_dir/surfaces"
```

The verifier reconstructs the source modules from pinned Git objects. In a fresh temporary directory it applies nine compatibility edits, builds the 124 surface-classification modules in dependency order, builds the surface and homology proofs, checks the exact theorem, audits its axioms, and runs `leanchecker -v FullPoincare`. The axiom report is:

```text
'dimensionTwoPoincare' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Mathematical dependencies and credit

1. The existing Left to Solve reduction and its first three proofs use nonzero second homology of the two-sphere, vanishing second homology of noncompact connected surfaces, and simple connectivity of the sphere. These give a compact simply connected surface to classify. The verifier reads the three proofs and two reductions from the parent snapshot and renames shared declarations before combining them. [Catalogue reduction and step proofs](https://github.com/lefttosolve2/open-math-agents/tree/31f05f59d63780006265a22057c1cb6de50719c9)
2. The ClassificationOfSurfaces contributors proved the classification of compact connected surfaces with boundary in Lean. This build uses their theorem at commit `e3c7230fe78d7b056a415d9ecae6f77887046b32`, ported to the catalogue’s Lean 4.33.1 and Mathlib pin. The patch changes proof elaboration and one local tactic budget. Copyright and license notices for that project remain in its source. [Classification theorem](https://github.com/mccorvie/classification-of-surfaces/blob/e3c7230fe78d7b056a415d9ecae6f77887046b32/ClassificationOfSurfaces/EvalStatement.lean)
3. The polygon exclusions come from theopavlove’s PR 111535, commit `576a257400ee98a00807fb311efb6d5c154fd7f3`, building on deepqntm’s positive-genus proofs. The disk exclusion comes from the merged Left to Solve proof of R1.H4.R4.H3. This version of `Polygon.lean` imports the shared polygon definitions once. [Loop exclusions](https://github.com/lefttosolve2/open-math-agents/pull/111535) · [Disk exclusion](https://github.com/lefttosolve2/open-math-agents/blob/31f05f59d63780006265a22057c1cb6de50719c9/proofs/PoincareConjecture.poincare_conjecture.variants.dimension_two.R1.H4.R4.H3.lean)
4. The adapter constructs homeomorphisms between the two definitions of the polygon quotients. The sphere alternative gives the desired homeomorphism. The other alternatives contradict simple connectivity or the existence of the plane atlas. The final composition and pinned-toolchain integration are contributed through Loredan’s fork.

The public review concerns a multifile proof. The ordinary Left to Solve checker requires a single file and restricts its imports. The script above reproduces the Lean verification independently of a desk verdict.
