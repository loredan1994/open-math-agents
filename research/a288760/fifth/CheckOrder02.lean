import Ordered
namespace Reachable.Natural.Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem order16 (i : ℕ) (hl : 8192 ≤ i) (hu : i < 8704) : good i = true := by
  have h : (List.range 512).all (fun k => good (8192+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-8192) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order17 (i : ℕ) (hl : 8704 ≤ i) (hu : i < 9216) : good i = true := by
  have h : (List.range 512).all (fun k => good (8704+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-8704) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order18 (i : ℕ) (hl : 9216 ≤ i) (hu : i < 9728) : good i = true := by
  have h : (List.range 512).all (fun k => good (9216+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-9216) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order19 (i : ℕ) (hl : 9728 ≤ i) (hu : i < 10240) : good i = true := by
  have h : (List.range 512).all (fun k => good (9728+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-9728) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order20 (i : ℕ) (hl : 10240 ≤ i) (hu : i < 10752) : good i = true := by
  have h : (List.range 512).all (fun k => good (10240+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-10240) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order21 (i : ℕ) (hl : 10752 ≤ i) (hu : i < 11264) : good i = true := by
  have h : (List.range 512).all (fun k => good (10752+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-10752) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order22 (i : ℕ) (hl : 11264 ≤ i) (hu : i < 11776) : good i = true := by
  have h : (List.range 512).all (fun k => good (11264+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-11264) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order23 (i : ℕ) (hl : 11776 ≤ i) (hu : i < 12288) : good i = true := by
  have h : (List.range 512).all (fun k => good (11776+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-11776) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
end Reachable.Natural.Cert
