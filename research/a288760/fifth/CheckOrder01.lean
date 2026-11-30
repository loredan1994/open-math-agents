import Ordered
namespace Reachable.Natural.Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem order8 (i : ℕ) (hl : 4096 ≤ i) (hu : i < 4608) : good i = true := by
  have h : (List.range 512).all (fun k => good (4096+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-4096) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order9 (i : ℕ) (hl : 4608 ≤ i) (hu : i < 5120) : good i = true := by
  have h : (List.range 512).all (fun k => good (4608+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-4608) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order10 (i : ℕ) (hl : 5120 ≤ i) (hu : i < 5632) : good i = true := by
  have h : (List.range 512).all (fun k => good (5120+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-5120) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order11 (i : ℕ) (hl : 5632 ≤ i) (hu : i < 6144) : good i = true := by
  have h : (List.range 512).all (fun k => good (5632+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-5632) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order12 (i : ℕ) (hl : 6144 ≤ i) (hu : i < 6656) : good i = true := by
  have h : (List.range 512).all (fun k => good (6144+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-6144) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order13 (i : ℕ) (hl : 6656 ≤ i) (hu : i < 7168) : good i = true := by
  have h : (List.range 512).all (fun k => good (6656+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-6656) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order14 (i : ℕ) (hl : 7168 ≤ i) (hu : i < 7680) : good i = true := by
  have h : (List.range 512).all (fun k => good (7168+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-7168) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order15 (i : ℕ) (hl : 7680 ≤ i) (hu : i < 8192) : good i = true := by
  have h : (List.range 512).all (fun k => good (7680+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-7680) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
end Reachable.Natural.Cert
