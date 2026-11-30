import SmallCore
namespace ReversalSixes.SmallCuts
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem clear3 : (Deep.heads 0).all (clear 3) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem clear4 : (Deep.heads 1).all (clear 4) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem clear5 : (Deep.heads 2).all (clear 5) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem clear6 : (Deep.heads 3).all (clear 6) = true := by decide +kernel
end ReversalSixes.SmallCuts
