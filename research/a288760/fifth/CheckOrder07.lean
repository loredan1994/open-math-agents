import Ordered
namespace Reachable.Natural.Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem order56 (i : ℕ) (hl : 28672 ≤ i) (hu : i < 29184) : good i = true := by
  have h : (List.range 512).all (fun k => good (28672+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-28672) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order57 (i : ℕ) (hl : 29184 ≤ i) (hu : i < 29696) : good i = true := by
  have h : (List.range 512).all (fun k => good (29184+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-29184) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order58 (i : ℕ) (hl : 29696 ≤ i) (hu : i < 30208) : good i = true := by
  have h : (List.range 512).all (fun k => good (29696+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-29696) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order59 (i : ℕ) (hl : 30208 ≤ i) (hu : i < 30720) : good i = true := by
  have h : (List.range 512).all (fun k => good (30208+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-30208) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order60 (i : ℕ) (hl : 30720 ≤ i) (hu : i < 31232) : good i = true := by
  have h : (List.range 512).all (fun k => good (30720+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-30720) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order61 (i : ℕ) (hl : 31232 ≤ i) (hu : i < 31744) : good i = true := by
  have h : (List.range 512).all (fun k => good (31232+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-31232) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order62 (i : ℕ) (hl : 31744 ≤ i) (hu : i < 32256) : good i = true := by
  have h : (List.range 512).all (fun k => good (31744+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-31744) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order63 (i : ℕ) (hl : 32256 ≤ i) (hu : i < 32768) : good i = true := by
  have h : (List.range 512).all (fun k => good (32256+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-32256) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
end Reachable.Natural.Cert
