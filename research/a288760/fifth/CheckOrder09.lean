import Ordered
namespace Reachable.Natural.Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem order72 (i : ℕ) (hl : 36864 ≤ i) (hu : i < 37376) : good i = true := by
  have h : (List.range 512).all (fun k => good (36864+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-36864) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order73 (i : ℕ) (hl : 37376 ≤ i) (hu : i < 37760) : good i = true := by
  have h : (List.range 384).all (fun k => good (37376+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-37376) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
end Reachable.Natural.Cert
