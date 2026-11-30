import Synthesis
import Right
import Records
import Marks
import Moments
namespace Vincular
open OMA.S_mo_290487

/-- The open refinement expressed entirely in the original permutation. -/
def plainRight (w : Word) : ℕ × ℕ × ℕ × ℕ :=
  (w.idxOf 1-w.idxOf 2-1, w.length-w.idxOf 1,
  ((positions w).filter fun i => entry w i == i+2).length,
  rightRecords (fun a b => a<b) w)

theorem rightStats_eq_plain {w : Word} (hw : StandardWord w) (hn : 2≤w.length) :
    rightStats w = plainRight w := by
  simp only [rightStats, plainRight, anchoredOne_transform hw hn,
    rightRecords_transform hw (by omega)]

theorem refined_iff_plain (n : ℕ) :
    distribution (n+2) leftStats = distribution (n+2) rightStats ↔
    distribution (n+2) leftStats = distribution (n+2) plainRight := by
  have he : distribution (n+2) rightStats = distribution (n+2) plainRight := by
    apply distribution_congr_equiv _ _ _ (Equiv.refl _)
    intro π
    change rightStats (word π) = plainRight (word π)
    apply rightStats_eq_plain
    · simpa only [StandardWord,word,List.length_ofFn] using word_perm π
    · simp only [word,List.length_ofFn]; omega
  rw [he]

theorem one_refined : distribution 1 leftStats = distribution 1 rightStats := by
  apply distribution_congr_equiv _ _ _ (Equiv.refl _)
  intro π
  have e : π = Equiv.refl _ := Subsingleton.elim _ _
  subst π
  decide

theorem full_of_plain (h : ∀ n, distribution (n+2) leftStats = distribution (n+2) plainRight) :
    (∀ n : ℕ, distribution n anchoredTwo =
      distribution n (fun w => anchoredOne (invKreweras (simionSchmidt w)))) ∧
    (∀ n : ℕ, 0 < n → distribution n leftStats = distribution n rightStats) := by
  refine ⟨unrefined, ?_⟩
  intro n hn
  obtain _|_|n := n
  · omega
  · exact one_refined
  · exact (refined_iff_plain n).mpr (h n)
#print axioms full_of_plain
end Vincular
