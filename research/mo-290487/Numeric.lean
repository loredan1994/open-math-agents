import Compatibility
namespace Vincular
open OMA.S_mo_290487

def admissibleSlice (n : ℕ) (k : Option ℕ) (a : ℕ) : Prop :=
  match k with
  | none => 0<a ∧ a≤n+2
  | some b => 0<a ∧ a<n+2-b

theorem left_slice_numeric {n k a r} {π : PermN n} (hk : k ≠ some 0)
    (h : π∈slice Lstat k a r) : admissibleSlice n k a := by
  have H := (Finset.mem_filter.mp h).2
  change (_ ∨ _ = some (anchoredTwo (word π))) ∧ entry (word π) 0 = a ∧ _ at H
  have ha : entry (word π) 0=(π 0).val+1 := entry_word π 0
  have bound := (π 0).isLt
  cases k with
  | none => unfold admissibleSlice; omega
  | some b =>
    have hp : 0<b := by by_contra! nh; exact hk (by congr 1;omega)
    have e : anchoredTwo (word π)=b := by simpa [eq_comm] using H.1
    have ref := (positive_left_iff π hp).mp ⟨e,H.2.1⟩
    unfold admissibleSlice; omega

theorem right_slice_numeric {n k a r} {π : PermN n} (hk : k ≠ some 0)
    (h : π∈slice Rstat k a r) : admissibleSlice n k a := by
  have H := (Finset.mem_filter.mp h).2
  have l : (word π).length=n+2 := List.length_ofFn
  change (_ ∨ _ = some ((word π).idxOf 1-(word π).idxOf 2-1)) ∧ (word π).length-(word π).idxOf 1=a ∧ _ at H
  rw [l] at H
  have ix : (word π).idxOf 1=(π.symm 0).val := idxOf_word π 0
  have hb := (π.symm 0).isLt
  cases k with
  | none => unfold admissibleSlice; omega
  | some b =>
    have hp : 0<b := by by_contra! nh; exact hk (by congr 1;omega)
    have e : (word π).idxOf 1-(word π).idxOf 2-1=b := by simpa [eq_comm] using H.1
    have ref := (positive_right_iff π hp).mp ⟨e,H.2.1⟩
    exact ⟨ref.2.1,ref.1⟩

theorem outside_fibers (n : ℕ) (k : Option ℕ) (hk : k ≠ some 0) (a r : ℕ)
    (E : Finset (Fin (n+1))) (bad : ¬admissibleSlice n k a) :
    ((slice (@Lstat n) k a r).filter fun π => E ⊆ leftMarks π).card =
      ((slice (@Rstat n) k a r).filter fun σ => E.map (markFor n a).toEmbedding ⊆ rightMarks σ).card := by
  have hl : slice (@Lstat n) k a r = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun _ h => bad (left_slice_numeric hk h)
  have hr : slice (@Rstat n) k a r = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun _ h => bad (right_slice_numeric hk h)
  simp [hl,hr]
end Vincular
