import SixJoinBridge
import JoinProof

/-- Counts of square-valued boards of widths 13 through 18 with nine window sums of five
and an orthogonally adjacent equal entry at every position. -/
theorem OMA.solution : OMA.R_oeis_a146126_R1.H2 :=
  HardinSixGrids.of_geometry (HardinSixGrids.signed_geometry_of_join GridJoin.signed_join)

#print axioms OMA.solution
