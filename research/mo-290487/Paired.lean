import Catalogue
namespace Vincular
open OMA.S_mo_290487
/-- The bijection proving the first conjecture also transports the first
value to the transformed number of right-to-left maxima. -/
theorem first_value_transport {n : ℕ} (π : Equiv.Perm (Fin (n+2))) :
    entry (word π) 0 =
      rightRecords (fun a b => a>b) (invKreweras (simionSchmidt (word (anchorEquiv (n+2) π)))) := by
  let σ := anchorEquiv (n+2) π
  have hw : StandardWord (word σ) := by simpa only [StandardWord,word,List.length_ofFn] using word_perm σ
  rw [rightRecords_transform hw (by simp only [word,List.length_ofFn]; omega),
      show entry (word π) 0 = (π 0).val+1 from entry_word π 0]
  have hv := idxOf_word σ (0 : Fin (n+2))
  simp only [Fin.val_zero] at hv
  change (π 0).val + 1 = (word σ).length - (word σ).idxOf 1
  rw [hv]
  change _ = (word σ).length - (letterMap (π 0) (π 0)).val
  rw [letterMap_self]
  simp only [word,List.length_ofFn,Fin.rev]
  have := (π 0).isLt
  omega

theorem paired_distribution (n : ℕ) :
    distribution n (fun w => (anchoredTwo w, entry w 0)) =
    distribution n (fun w => ((rightStats w).1,(rightStats w).2.1)) := by
  obtain _|_|n := n
  · apply distribution_congr_equiv _ _ _ (Equiv.refl _)
    intro π; have eq : π = Equiv.refl _ := Subsingleton.elim _ _
    subst π; decide
  · apply distribution_congr_equiv _ _ _ (Equiv.refl _)
    intro π; have eq : π = Equiv.refl _ := by
      ext i
      change (π i).val=i.val
      have := i.isLt; have := (π i).isLt; omega
    subst π; decide
  · apply distribution_congr_equiv _ _ _ (anchorEquiv _)
    intro π
    apply Prod.ext
    · change anchoredTwo _ = anchoredOne (invKreweras (simionSchmidt _))
      rw [anchor_gap]
      symm
      apply anchoredOne_transform
      · simpa only [StandardWord,word,List.length_ofFn] using word_perm _
      · simp only [word,List.length_ofFn]; omega
    · exact first_value_transport π
#print axioms paired_distribution
end Vincular
