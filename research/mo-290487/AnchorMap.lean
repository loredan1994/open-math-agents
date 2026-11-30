import Statement
namespace Vincular
open OMA.S_mo_290487
/-- Move the first letter to its reflected position. Arrange the two intervals
on either side of the letter in the order needed for the anchor gap. -/
def letterMap {n : ℕ} (a : Fin n) : Equiv.Perm (Fin n) where
  toFun x := ⟨if x.val = a.val then n-1-a.val else if a.val < x.val then x.val-a.val-1 else n-a.val+x.val, by
    have := x.isLt; have := a.isLt; split <;> (try split) <;> omega⟩
  invFun y := ⟨if y.val = n-1-a.val then a.val else if y.val < n-1-a.val then y.val+a.val+1 else y.val-(n-a.val), by
    have := y.isLt; have := a.isLt; split <;> (try split) <;> omega⟩
  left_inv x := by
    apply Fin.ext
    have := x.isLt; have := a.isLt
    dsimp only
    split_ifs <;> omega
  right_inv x := by
    apply Fin.ext
    have := x.isLt; have := a.isLt
    dsimp only
    split_ifs <;> omega

@[simp] theorem letterMap_self {n} (a : Fin n) : letterMap a a = a.rev := by
  apply Fin.ext
  simp [letterMap, Fin.rev]
  omega

def anchorForward {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) :=
  (π.trans (letterMap (π 0))).symm

def anchorBackward {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :=
  σ.symm.trans (letterMap (σ.symm 0).rev).symm

def anchorEquiv (n : ℕ) [NeZero n] : Equiv.Perm (Equiv.Perm (Fin n)) where
  toFun := anchorForward
  invFun := anchorBackward
  left_inv π := by
    ext i
    simp [anchorForward, anchorBackward]
  right_inv σ := by
    have h : (letterMap (σ.symm 0).rev).symm (σ.symm 0) = (σ.symm 0).rev := by
      apply (letterMap (σ.symm 0).rev).injective
      simp
    ext i
    simp [anchorForward,anchorBackward,h]

abbrev word {n : ℕ} (π : Equiv.Perm (Fin n)) : Word :=
  List.ofFn fun i => (π i).val + 1

@[simp] theorem entry_word {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    entry (word π) i.val = (π i).val+1 := by
  simp [entry, word, i.isLt]

theorem idxOf_word {n : ℕ} (π : Equiv.Perm (Fin n)) (a : Fin n) :
    (word π).idxOf (a.val+1) = (π.symm a).val := by
  have hn : (word π).Nodup := List.nodup_ofFn_ofInjective
    (fun _ _ h => π.injective (Fin.ext (Nat.add_right_cancel h)))
  have hi : (π.symm a).val < (word π).length := by simpa [word] using (π.symm a).isLt
  simpa [word] using hn.idxOf_getElem (π.symm a).val hi

theorem word_perm {n} (π : Equiv.Perm (Fin n)) :
    (word π).Perm ((List.range n).map (·+1)) := by
  have he : (List.range n).map (·+1) = List.ofFn (fun i : Fin n => i.val+1) := by
    apply List.ext_getElem <;> simp
  rw [he]
  exact π.ofFn_comp_perm (fun i : Fin n => i.val+1)

end Vincular
