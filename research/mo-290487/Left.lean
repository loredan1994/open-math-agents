import AnchorMap
namespace Vincular
open OMA.S_mo_290487

theorem filter_range_gt (n b : ℕ) :
    ((List.range n).filter (fun k => decide (b < k+1))).length = n-b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : b ≤ n <;> simp [List.filter_cons, h, Nat.lt_succ_iff] <;> omega

theorem entries_map (w : Word) : (positions w).map (entry w) = w := by
  apply List.ext_getElem
  · simp [positions]
  · intro i _ h
    simp [positions,entry,h]

theorem anchoredTwo_asc (w : Word) (hu : w.Perm ((List.range w.length).map (·+1)))
    (ha : entry w 0 < entry w 1) :
    anchoredTwo w = w.length - entry w 1 := by
  have he : ((positions w).filter fun k =>
      1 < k && entry w 0 < entry w 1 && entry w 1 < entry w k) =
      ((positions w).filter fun k => decide (entry w 1 < entry w k)) := by
    apply List.filter_congr
    intro k hk
    by_cases h : 1 < k
    · simp [h, ha]
    · interval_cases k <;> simp [ha, Nat.not_lt.mpr ha.le]
  rw [anchoredTwo, he]
  let p := fun v : ℕ => decide (entry w 1 < v)
  have heq : ((positions w).filter (p ∘ entry w)).length = (w.filter p).length := by
    conv_rhs => rw [← entries_map w, List.filter_map, List.length_map]
  change ((positions w).filter (p ∘ entry w)).length = _
  rw [heq, (hu.filter p).length_eq, List.filter_map, List.length_map]
  exact filter_range_gt _ _

theorem anchoredTwo_eval {n : ℕ} (π : Equiv.Perm (Fin (n+2))) :
    anchoredTwo (word π) = if (π 0).val < (π 1).val then n+1-(π 1).val else 0 := by
  have a : entry (word π) 0 = (π 0).val+1 := entry_word π 0
  have b : entry (word π) 1 = (π 1).val+1 := by simpa using entry_word π 1
  by_cases h : (π 0).val < (π 1).val
  · rw [if_pos h, anchoredTwo_asc]
    · rw [b]
      simp only [word, List.length_ofFn]
      omega
    · simpa [word] using word_perm π
    · omega
  · rw [if_neg h, anchoredTwo]
    have hd : ¬ entry (word π) 0 < entry (word π) 1 := by omega
    simp only [decide_eq_false hd, Bool.and_false, Bool.false_and ]
    simp
end Vincular
