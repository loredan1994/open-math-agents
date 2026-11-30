import NormalizedRight
import RunsFiberEmpty
/-! The answer to FindStat's question and its simultaneous four-statistic refinement.
The upstream definitions and encodings are due to SantaDemolisher. -/
namespace Vincular
theorem full_solution : type_of% @OMA.S_mo_290487.main := by
  classical
  apply root_of_marked_counts
  intro n k hk a r E
  by_cases valid : admissibleSlice n k a
  · cases k with
    | none =>
      obtain ⟨ha,hb⟩ := valid
      change (Runs.leftSlice none a r E).card =
        (Pins.rightSlice none a r (E.map (markFor n a).toEmbedding)).card
      by_cases hf : ∀ i∈E, i.val+2≠a
      · rw [Runs.count_none E ha hb hf,count_right_none E ha hb hf,counts_equal]
      · rw [Runs.none_forbidden E hf,no_right_none E ha hb hf]
    | some k =>
      have pos : 0<k := by by_contra! h; exact hk (by congr 1; omega)
      obtain ⟨ha,hb⟩ := valid
      change (Runs.leftSlice (some k) a r E).card =
        (Pins.rightSlice (some k) a r (E.map (markFor n a).toEmbedding)).card
      by_cases h : (∀ i∈E,i.val+2≠a) ∧ (∀ i∈E,i.val+2=n+2-k ↔ i.val+1=a)
      · obtain ⟨hf,ho⟩ := h
        rw [count_right_some pos E ha hb hf ho]
        by_cases hm : a∈Runs.edges E
        · obtain ⟨i,hi,he⟩ := Runs.mem_edges.mp hm
          have adj := (ho i hi).mpr he.symm
          rw [if_pos hm,Runs.count_collapsed E pos (by omega) ha (by omega) hf hm,counts_equal]
        · have hs : ∀ i∈E, i.val+2≠n+2-k := by
            intro i hi e
            exact hm (Runs.mem_edges.mpr ⟨i,hi,((ho i hi).mp e).symm⟩)
          rw [if_neg hm,Runs.count_pair E pos (by omega) ha hb hf hm hs,counts_equal]
      · rw [Runs.some_forbidden E pos h,no_right_some pos E ha hb h]
  · exact outside_fibers n k hk a r E valid

#print axioms full_solution
end Vincular
