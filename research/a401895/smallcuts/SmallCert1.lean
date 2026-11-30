import SmallCore
namespace ReversalSixes.SmallCuts
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem clear7 : (Deep.heads 4).all (clear 7) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem clear8 : (Deep.heads 5).all (clear 8) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem clear9 : (Deep.heads 6).all (clear 9) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem clear10 : (Deep.heads 7).all (clear 10) = true := by decide +kernel
end ReversalSixes.SmallCuts
