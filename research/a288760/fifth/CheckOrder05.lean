import Ordered
namespace Reachable.Natural.Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem order40 (i : ℕ) (hl : 20480 ≤ i) (hu : i < 20992) : good i = true := by
  have h : (List.range 512).all (fun k => good (20480+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-20480) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order41 (i : ℕ) (hl : 20992 ≤ i) (hu : i < 21504) : good i = true := by
  have h : (List.range 512).all (fun k => good (20992+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-20992) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order42 (i : ℕ) (hl : 21504 ≤ i) (hu : i < 22016) : good i = true := by
  have h : (List.range 512).all (fun k => good (21504+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-21504) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order43 (i : ℕ) (hl : 22016 ≤ i) (hu : i < 22528) : good i = true := by
  have h : (List.range 512).all (fun k => good (22016+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-22016) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order44 (i : ℕ) (hl : 22528 ≤ i) (hu : i < 23040) : good i = true := by
  have h : (List.range 512).all (fun k => good (22528+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-22528) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order45 (i : ℕ) (hl : 23040 ≤ i) (hu : i < 23552) : good i = true := by
  have h : (List.range 512).all (fun k => good (23040+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-23040) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order46 (i : ℕ) (hl : 23552 ≤ i) (hu : i < 24064) : good i = true := by
  have h : (List.range 512).all (fun k => good (23552+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-23552) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order47 (i : ℕ) (hl : 24064 ≤ i) (hu : i < 24576) : good i = true := by
  have h : (List.range 512).all (fun k => good (24064+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-24064) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
end Reachable.Natural.Cert
