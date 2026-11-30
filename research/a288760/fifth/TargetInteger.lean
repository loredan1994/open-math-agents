import SixthInputs
namespace Reachable.Natural.Small
open OMA.S_oeis_a288760

/-- For a positive integer target one scan of the fifth round suffices.
For the quotient case x is the denominator of the ordered pair. -/
theorem target_iff (k : ℕ) (hk : 0 < k) :
    (k : ℚ) ∈ S 6 ↔ ∃ x ∈ S 5,
      (k : ℚ) - x ∈ S 5 ∨ x + k ∈ S 5 ∨
      (x ≠ 0 ∧ (k : ℚ) / x ∈ S 5) ∨ (x ≠ 0 ∧ (k : ℚ) * x ∈ S 5) := by
  have hp : (0 : ℚ) < k := by exact_mod_cast hk
  change (k : ℚ) ∈ S (5+1) ↔ _
  rw [S]
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨⟨a,b⟩,⟨ha,hb⟩,h⟩,_⟩
    change (k:ℚ) = a+b ∨ (k:ℚ) = a-b ∨ (k:ℚ) = a*b ∨ (k:ℚ) = a/b at h
    rcases h with h|h|h|h
    · exact ⟨a,ha,Or.inl (by simpa [h] using hb)⟩
    · exact ⟨b,hb,Or.inr (Or.inl (by simpa [h,add_comm] using ha))⟩
    · have hn : a ≠ 0 := by intro e; simp [e] at h; exact hk.ne' h
      exact ⟨a,ha,Or.inr (Or.inr (Or.inl ⟨hn,by simpa [h,hn] using hb⟩))⟩
    · have hn : b ≠ 0 := by intro e; simp [e] at h; exact hk.ne' h
      exact ⟨b,hb,Or.inr (Or.inr (Or.inr ⟨hn,by simpa [h,hn] using ha⟩))⟩
  · rintro ⟨x,hx,h⟩
    refine ⟨?_,hp.le⟩
    rcases h with h|h|⟨hn,h⟩|⟨hn,h⟩
    · exact ⟨(x,k-x),⟨hx,h⟩,Or.inl (by simp)⟩
    · exact ⟨(x+k,x),⟨h,hx⟩,Or.inr (Or.inl (by simp))⟩
    · exact ⟨(x,k/x),⟨hx,h⟩,Or.inr (Or.inr (Or.inl (by change (k:ℚ) = x * (k/x); field_simp)))⟩
    · exact ⟨(k*x,x),⟨h,hx⟩,Or.inr (Or.inr (Or.inr (by simp [hn])))⟩
end Reachable.Natural.Small
#print axioms Reachable.Natural.Small.target_iff
