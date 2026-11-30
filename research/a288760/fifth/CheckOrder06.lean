import Ordered
namespace Reachable.Natural.Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem order48 (i : ℕ) (hl : 24576 ≤ i) (hu : i < 25088) : good i = true := by
  have h : (List.range 512).all (fun k => good (24576+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-24576) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order49 (i : ℕ) (hl : 25088 ≤ i) (hu : i < 25600) : good i = true := by
  have h : (List.range 512).all (fun k => good (25088+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-25088) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order50 (i : ℕ) (hl : 25600 ≤ i) (hu : i < 26112) : good i = true := by
  have h : (List.range 512).all (fun k => good (25600+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-25600) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order51 (i : ℕ) (hl : 26112 ≤ i) (hu : i < 26624) : good i = true := by
  have h : (List.range 512).all (fun k => good (26112+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-26112) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order52 (i : ℕ) (hl : 26624 ≤ i) (hu : i < 27136) : good i = true := by
  have h : (List.range 512).all (fun k => good (26624+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-26624) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order53 (i : ℕ) (hl : 27136 ≤ i) (hu : i < 27648) : good i = true := by
  have h : (List.range 512).all (fun k => good (27136+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-27136) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order54 (i : ℕ) (hl : 27648 ≤ i) (hu : i < 28160) : good i = true := by
  have h : (List.range 512).all (fun k => good (27648+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-27648) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order55 (i : ℕ) (hl : 28160 ≤ i) (hu : i < 28672) : good i = true := by
  have h : (List.range 512).all (fun k => good (28160+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-28160) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
end Reachable.Natural.Cert
