import SmallCore
namespace ReversalSixes.SmallCuts
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem clear27 : (Deep.heads 24).all (clear 27) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem clear28 : (Deep.heads 25).all (clear 28) = true := by decide +kernel
end ReversalSixes.SmallCuts
