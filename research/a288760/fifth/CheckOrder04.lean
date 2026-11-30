import Ordered
namespace Reachable.Natural.Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem order32 (i : ℕ) (hl : 16384 ≤ i) (hu : i < 16896) : good i = true := by
  have h : (List.range 512).all (fun k => good (16384+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-16384) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order33 (i : ℕ) (hl : 16896 ≤ i) (hu : i < 17408) : good i = true := by
  have h : (List.range 512).all (fun k => good (16896+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-16896) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order34 (i : ℕ) (hl : 17408 ≤ i) (hu : i < 17920) : good i = true := by
  have h : (List.range 512).all (fun k => good (17408+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-17408) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order35 (i : ℕ) (hl : 17920 ≤ i) (hu : i < 18432) : good i = true := by
  have h : (List.range 512).all (fun k => good (17920+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-17920) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order36 (i : ℕ) (hl : 18432 ≤ i) (hu : i < 18944) : good i = true := by
  have h : (List.range 512).all (fun k => good (18432+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-18432) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order37 (i : ℕ) (hl : 18944 ≤ i) (hu : i < 19456) : good i = true := by
  have h : (List.range 512).all (fun k => good (18944+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-18944) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order38 (i : ℕ) (hl : 19456 ≤ i) (hu : i < 19968) : good i = true := by
  have h : (List.range 512).all (fun k => good (19456+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-19456) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
theorem order39 (i : ℕ) (hl : 19968 ≤ i) (hu : i < 20480) : good i = true := by
  have h : (List.range 512).all (fun k => good (19968+k)) = true := by decide +kernel
  have hi := (List.all_eq_true.mp h) (i-19968) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using hi
end Reachable.Natural.Cert
