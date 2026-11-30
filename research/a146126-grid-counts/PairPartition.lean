import PairCompleteBox
namespace HardinPairMargin
open Finset HardinLattice HardinSingle HardinPairCodes HardinGrow
open scoped Classical

theorem split_offsets (n : ℕ) (s t : Animal) (f : P → P → ℤ) :
    (∑ p ∈ board n, ∑ q ∈ board n, if q-p ∈ offsets s t then f p q else 0) =
    ∑ d ∈ offsets s t, ∑ z ∈ boardPairs n d, f z.1 z.2 := by
  unfold boardPairs
  rw [sum_fiberwise_eq_sum_filter ((board n) ×ˢ (board n)) (offsets s t)
    (fun z => z.2-z.1) (fun z => f z.1 z.2),sum_filter,sum_product]

/-- Relative entries already vanish on placements that fail the board conditions. -/
theorem conflict_value {n : ℕ} (s t : Animal) (p q : Cell n) (f : ℕ → ℤ) :
    (if pos q-pos p ∈ offsets s t then
      pairValue f (relEntry n s (pos p)) (relEntry n t (pos q)) else 0) =
    if (place s p).card=s.card ∧ zerosOK (place s p) ∧
       (place t q).card=t.card ∧ zerosOK (place t q) ∧
       GridBoardCoefficient.conflict (place s p) (place t q)
    then f (key (place s p)+key (place t q)) else 0 := by
  rw [relEntry_eq,relEntry_eq]
  by_cases hp : (place s p).card=s.card ∧ zerosOK (place s p)
  · by_cases hq : (place t q).card=t.card ∧ zerosOK (place t q)
    · simp [entry,hp.1,hp.2,hq.1,hq.2,conflict_iff_offsets hp.1 hq.1,pairValue]
    · simp only [entry,if_neg hq,pairValue,mul_zero,zero_mul,ite_self]
      split_ifs with cond
      · exact (hq ⟨cond.2.2.1,cond.2.2.2.1⟩).elim
      · rfl
  · simp only [entry,if_neg hp,pairValue,zero_mul,ite_self]
    split_ifs with cond
    · exact (hp ⟨cond.1,cond.2.1⟩).elim
    · rfl

#print axioms split_offsets
#print axioms conflict_value
end HardinPairMargin
