import EvalData
import EvalClassProof
namespace GridCRTData
open GridEval
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem masks_match : ∀ j : Fin 63, lane masks 1296 j = maskFor hKeys 1296 j := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem tag_bounds : ∀ k : Fin 1296, lane hIds 6 k < 36 ∧ digitValid (lane hKeys 36 k) = true := by decide +kernel

#print axioms masks_match
#print axioms tag_bounds
end GridCRTData
