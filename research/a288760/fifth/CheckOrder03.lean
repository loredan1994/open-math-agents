import Ordered
namespace Reachable.Natural.Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem order24 (i : ℕ) (hl : 12288 ≤ i) (hu : i < 12800) : good i = true := by
  have h : (List.range 512).all (fun k => good (12288+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-12288) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order25 (i : ℕ) (hl : 12800 ≤ i) (hu : i < 13312) : good i = true := by
  have h : (List.range 512).all (fun k => good (12800+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-12800) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order26 (i : ℕ) (hl : 13312 ≤ i) (hu : i < 13824) : good i = true := by
  have h : (List.range 512).all (fun k => good (13312+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-13312) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order27 (i : ℕ) (hl : 13824 ≤ i) (hu : i < 14336) : good i = true := by
  have h : (List.range 512).all (fun k => good (13824+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-13824) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order28 (i : ℕ) (hl : 14336 ≤ i) (hu : i < 14848) : good i = true := by
  have h : (List.range 512).all (fun k => good (14336+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-14336) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order29 (i : ℕ) (hl : 14848 ≤ i) (hu : i < 15360) : good i = true := by
  have h : (List.range 512).all (fun k => good (14848+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-14848) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order30 (i : ℕ) (hl : 15360 ≤ i) (hu : i < 15872) : good i = true := by
  have h : (List.range 512).all (fun k => good (15360+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-15360) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order31 (i : ℕ) (hl : 15872 ≤ i) (hu : i < 16384) : good i = true := by
  have h : (List.range 512).all (fun k => good (15872+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-15872) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
end Reachable.Natural.Cert
