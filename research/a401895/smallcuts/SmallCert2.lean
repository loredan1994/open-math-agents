import SmallCore
namespace ReversalSixes.SmallCuts
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem clear11 : (Deep.heads 8).all (clear 11) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem clear12 : (Deep.heads 9).all (clear 12) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem clear13 : (Deep.heads 10).all (clear 13) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem clear14 : (Deep.heads 11).all (clear 14) = true := by decide +kernel
end ReversalSixes.SmallCuts
