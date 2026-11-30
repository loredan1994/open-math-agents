import Ordered
namespace Reachable.Natural.Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem order0 (i : ℕ) (hl : 0 ≤ i) (hu : i < 512) : good i = true := by
  have h : (List.range 512).all (fun k => good (0+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-0) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order1 (i : ℕ) (hl : 512 ≤ i) (hu : i < 1024) : good i = true := by
  have h : (List.range 512).all (fun k => good (512+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-512) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order2 (i : ℕ) (hl : 1024 ≤ i) (hu : i < 1536) : good i = true := by
  have h : (List.range 512).all (fun k => good (1024+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-1024) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order3 (i : ℕ) (hl : 1536 ≤ i) (hu : i < 2048) : good i = true := by
  have h : (List.range 512).all (fun k => good (1536+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-1536) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order4 (i : ℕ) (hl : 2048 ≤ i) (hu : i < 2560) : good i = true := by
  have h : (List.range 512).all (fun k => good (2048+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-2048) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order5 (i : ℕ) (hl : 2560 ≤ i) (hu : i < 3072) : good i = true := by
  have h : (List.range 512).all (fun k => good (2560+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-2560) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order6 (i : ℕ) (hl : 3072 ≤ i) (hu : i < 3584) : good i = true := by
  have h : (List.range 512).all (fun k => good (3072+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-3072) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order7 (i : ℕ) (hl : 3584 ≤ i) (hu : i < 4096) : good i = true := by
  have h : (List.range 512).all (fun k => good (3584+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-3584) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
end Reachable.Natural.Cert
