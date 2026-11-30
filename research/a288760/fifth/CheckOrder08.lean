import Ordered
namespace Reachable.Natural.Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem order64 (i : ℕ) (hl : 32768 ≤ i) (hu : i < 33280) : good i = true := by
  have h : (List.range 512).all (fun k => good (32768+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-32768) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order65 (i : ℕ) (hl : 33280 ≤ i) (hu : i < 33792) : good i = true := by
  have h : (List.range 512).all (fun k => good (33280+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-33280) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order66 (i : ℕ) (hl : 33792 ≤ i) (hu : i < 34304) : good i = true := by
  have h : (List.range 512).all (fun k => good (33792+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-33792) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order67 (i : ℕ) (hl : 34304 ≤ i) (hu : i < 34816) : good i = true := by
  have h : (List.range 512).all (fun k => good (34304+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-34304) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order68 (i : ℕ) (hl : 34816 ≤ i) (hu : i < 35328) : good i = true := by
  have h : (List.range 512).all (fun k => good (34816+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-34816) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order69 (i : ℕ) (hl : 35328 ≤ i) (hu : i < 35840) : good i = true := by
  have h : (List.range 512).all (fun k => good (35328+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-35328) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order70 (i : ℕ) (hl : 35840 ≤ i) (hu : i < 36352) : good i = true := by
  have h : (List.range 512).all (fun k => good (35840+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-35840) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order71 (i : ℕ) (hl : 36352 ≤ i) (hu : i < 36864) : good i = true := by
  have h : (List.range 512).all (fun k => good (36352+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-36352) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
end Reachable.Natural.Cert
