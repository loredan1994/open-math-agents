# A288760 exact round-five proof

Lean 4.33.1 verifies that the fifth round contains exactly 37,761 rationals. It also verifies the complete ordered table. The sixth-round prediction remains open in Lean.

The 763 denominator masks give the upper bound. For the lower bound, the proof checks one pair of fourth-round inputs for each of the 37,761 dictionary entries. Strict ordering makes these rational values distinct. The final declarations are `Reachable.Natural.Cert.fifth` and `Reachable.Natural.Cert.fifth_input`.

The standalone checker submission for the proposed upper-bound child is in [ordinary](ordinary/oeis-a288760.R1.H1.lean). To check the exact result, use the target's pinned environment with OMAStatements.S_oeis_a288760 built. Place the files from `fifth` in one directory, add that directory to LEAN_PATH supplied by lake env, and run `lean -o Module.olean Module.lean` for each module in this order.

TreeRounds → Natural → NaturalStep → Tables → Cover → CoverData → CompactUpper → Tiles → Dict5 → Combine → Ordered → CheckOrder00 → CheckOrder01 → CheckOrder02 → CheckOrder03 → CheckOrder04 → CheckOrder05 → CheckOrder06 → CheckOrder07 → CheckOrder08 → CheckOrder09 → OrderAll → Witness → AllLower → ExactAssembly → CertifiedFifth

Markus Sigg supplied the sixth-round prediction. Sudharsan Rajendiran registered the statement. kenja-b and perturbedmuffin checked smaller rounds. diptobiswas independently verified the sixth-round total twice outside Lean and proved height and encoding bounds. The kernel proofs here use normalized integer pairs, explicit witnesses and checked denominator masks.
