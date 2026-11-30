import SmallCore
namespace ReversalSixes.SmallCuts
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem clear15 : (Deep.heads 12).all (clear 15) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem clear16 : (Deep.heads 13).all (clear 16) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem clear17 : (Deep.heads 14).all (clear 17) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem clear18 : (Deep.heads 15).all (clear 18) = true := by decide +kernel
end ReversalSixes.SmallCuts
