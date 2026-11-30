import Simion
import Bijection
import RightAnchor

/-! The gap statistic and the unrefined assertion of the FindStat question. -/
namespace Vincular
open OMA.S_mo_290487

theorem ss_gap {w : Word} (hw : StandardWord w) (hn : 2≤w.length) :
    (simionSchmidt w).idxOf 1 - (simionSchmidt w).idxOf 2 - 1 = w.idxOf 1 - w.idxOf 2 - 1 := by
  have nd := std_nodup hw
  have pos : ∀ x∈w, 0<x := fun x h => ((std_mem hw x).mp h).1
  have one : 1 ∈ w := (std_mem hw 1).mpr ⟨by omega,by omega⟩
  have two : 2 ∈ w := (std_mem hw 2).mpr ⟨by omega,hn⟩
  rw [VincularSimion.idx_one nd pos one]
  by_cases h : w.idxOf 2 < w.idxOf 1
  · rw [VincularSimion.idx_two_before nd pos one two h]
  · have ne : w.idxOf 1 ≠ w.idxOf 2 := by simp [List.idxOf_inj one]
    have lt := VincularSimion.idx_two_after nd pos one two (by omega)
    omega

private theorem small_anchor {w : Word} (h : w.length≤1) :
    anchoredTwo w = anchoredOne (invKreweras (simionSchmidt w)) := by
  rcases w with _|⟨a,_|⟨b,l⟩⟩
  · rfl
  · simp [anchoredOne,anchoredTwo,invKreweras,simionSchmidt,positions, leftMin, List.range_succ]
  · simp at h

theorem anchoredOne_transform {w : Word} (hw : StandardWord w) (hn : 2 ≤ w.length) :
    anchoredOne (invKreweras (simionSchmidt w)) = w.idxOf 1 - w.idxOf 2 - 1 := by
  apply (anchoredOne_inv (ss_standard hw) (by simpa using hn) ?_).trans (ss_gap hw hn)
  intro i j k ij jk hk
  exact VincularSimion.no_triple w ij jk (by simpa using hk)

theorem unrefined : ∀ n : ℕ, distribution n anchoredTwo =
    distribution n (fun w => anchoredOne (invKreweras (simionSchmidt w))) := by
  intro n
  by_cases small : n ≤ 1
  · apply distribution_congr_equiv _ _ _ (Equiv.refl _)
    intro π
    apply small_anchor
    simpa [word] using small
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    rw [left_gap_distribution]
    apply distribution_congr_equiv _ _ _ (Equiv.refl _)
    intro π
    change (word π).idxOf 1 - (word π).idxOf 2 - 1 = anchoredOne (invKreweras (simionSchmidt (word π)))
    let w := word π
    have hw : StandardWord w := by simpa [w, StandardWord, word] using word_perm π
    have length : 2≤w.length := by simp [w]
    exact (anchoredOne_transform hw length).symm

#print axioms anchoredOne_transform
#print axioms unrefined
end Vincular
