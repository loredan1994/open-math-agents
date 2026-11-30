import EvalMaskProof

namespace GridEval

theorem list_hist_range (hist : Array Term) :
    (List.range hist.size).map (fun k => hist[k]!) = hist.toList := by
  apply List.ext_getElem
  · simp
  · intro n hn hm
    simpa using (getElem!_pos hist n (by simpa using hm))

theorem indexed_perm (hist : Array Term) (masks : Array Nat)
    (hm : ∀ j<63, masks[j]! = mkIndexMask hist j) (s i : Nat)
    (hi : i<9) (hs : ∀ j<9, digit s j ≤ 5)
    (fit : ∀ t ∈ hist.toList, fits t.1 s = true ↔ ∀ j<9,digit t.1 j ≤ digit s j) :
    (indexedTerms hist masks s i).Perm (termList hist.toList s i) := by
  let ok : Nat → Bool := fun k => fits hist[k]!.1 s && digit hist[k]!.1 i != 0
  let b := candidateBits masks s i
  have upper : b < 2^hist.size := by
    by_cases hb : b=0
    · simp [hb]
    · apply (Nat.log2_lt hb).mp
      by_contra! too
      have hit : b.testBit b.log2 = true := Nat.testBit_log2 hb
      have good := (candidate_test hm s i hi hs b.log2).mp hit
      omega
  have perm : (bitKeys hist.size b).Perm ((List.range hist.size).filter ok) := by
    apply (List.perm_ext_iff_of_nodup (bitKeys_nodup _ _ upper) ((List.nodup_range).filter _)).mpr
    intro k
    rw [bitKeys_mem _ _ _ upper,candidate_test hm s i hi hs,List.mem_filter,List.mem_range]
    by_cases hk : k<hist.size
    · have mem : hist[k]! ∈ hist.toList := by simpa [getElem!_pos hist k hk] using (Array.getElem_mem (xs:=hist) hk)
      have fit' := fit _ mem
      simp only [getElem!_pos hist k hk] at fit'
      simp [hk,ok,fit',and_comm]
    · simp [hk]
  unfold indexedTerms
  refine (perm.map (fun k => (s-hist[k]!.1, (digit hist[k]!.1 i : Int)*hist[k]!.2))).trans ?_
  rw [←list_hist_range hist]
  unfold termList
  rw [List.filterMap_map]
  apply List.Perm.of_eq
  induction (List.range hist.size) with
  | nil => rfl
  | cons a l ih =>
    by_cases h : fits hist[a]!.1 s && digit hist[a]!.1 i != 0
    · simp only [List.filter_cons,List.filterMap_cons,ok,Function.comp_apply,h,if_true,List.map_cons,List.filterMap_cons_some]
      rw [ih]
      rfl
    · have hf := Bool.eq_false_iff.mpr h
      simp only [List.filter_cons,List.filterMap_cons,ok,Function.comp_apply,hf,Bool.false_eq_true,if_false,List.filterMap_cons_none]
      exact ih

end GridEval
