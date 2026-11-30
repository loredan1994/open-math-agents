import Paired
namespace Vincular
open OMA.S_mo_290487
/-- Take a positive anchor count k; it uniquely specifies the second letter
on the left and the position of 2 on the right, after the first is fixed. -/
theorem positive_left_iff {n k a : ℕ} (π : Equiv.Perm (Fin (n+2))) (hk : 0<k) :
    anchoredTwo (word π)=k ∧ entry (word π) 0=a ↔
    a<n+2-k ∧ k≤n+2 ∧ entry (word π) 0=a ∧ entry (word π) 1=n+2-k := by
  rw [anchoredTwo_eval]
  have ha : entry (word π) 0=(π 0).val+1 := entry_word π 0
  have hb : entry (word π) 1=(π 1).val+1 := by simpa using entry_word π 1
  have h0 := (π 0).isLt
  have h1 := (π 1).isLt
  split_ifs <;> omega

theorem positive_right_iff {n k a : ℕ} (π : Equiv.Perm (Fin (n+2))) (hk : 0<k) :
    ((word π).idxOf 1 - (word π).idxOf 2 - 1 = k ∧ n+2-(word π).idxOf 1=a) ↔
    a<n+2-k ∧ 0<a ∧ (word π).idxOf 1=n+2-a ∧ (word π).idxOf 2=n+2-k-a-1 := by
  have h1 := idxOf_word π (0 : Fin (n+2))
  have h2 := idxOf_word π (1 : Fin (n+2))
  simp only [Fin.val_zero,Fin.val_one] at h1 h2
  change (word π).idxOf 1 = (π.symm 0).val at h1
  change (word π).idxOf 2 = (π.symm 1).val at h2
  rw [h1,h2]
  have b1 := (π.symm 0).isLt
  have b2 := (π.symm 1).isLt
  omega
end Vincular
