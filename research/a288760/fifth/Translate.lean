import Tables
namespace Reachable.Translation
open OMA.S_oeis_a288760

private theorem add_reach {x y : ℚ} (hx : x ∈ S 5) (hy : y ∈ S 5)
    (hp : 0 ≤ x+y) : x+y ∈ S 6 := by
  change _ ∈ Finset.filter _ (Finset.biUnion _ _)
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
    ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,by simp⟩,hp⟩

private theorem sub_reach {x y : ℚ} (hx : x ∈ S 5) (hy : y ∈ S 5)
    (hp : 0 ≤ x-y) : x-y ∈ S 6 := by
  change _ ∈ Finset.filter _ (Finset.biUnion _ _)
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
    ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,by simp⟩,hp⟩

/-- The bits of both shifts account for sums and nonnegative differences from
the numerator row. The last test handles subtraction in the reverse order. -/
def hit (mask t k : ℕ) : Bool :=
  ((mask <<< t) ||| (mask >>> t)).testBit k || (decide (k ≤ t) && mask.testBit (t-k))

theorem sixth {mask d a k : ℕ} (hd : 0 < d) (ha : (a : ℚ) ∈ S 5)
    (row : ∀ i, mask.testBit i = true → (i : ℚ)/d ∈ S 5)
    (ok : hit mask (a*d) k = true) : (k : ℚ)/d ∈ S 6 := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have pos : 0 ≤ (k:ℚ)/d := by positivity
  simp only [hit,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with (⟨hle,h1⟩ | h2) | ⟨hle,h3⟩
  · have eq : ((k-a*d:ℕ):ℚ)/d + a = (k:ℚ)/d := by
      rw [Nat.cast_sub hle]; push_cast; field_simp; ring
    exact eq ▸ add_reach (row _ h1) ha (eq.symm ▸ pos)
  · have eq : ((a*d+k:ℕ):ℚ)/d - a = (k:ℚ)/d := by push_cast; field_simp; ring
    exact eq ▸ sub_reach (row _ h2) ha (eq.symm ▸ pos)
  · have eq : (a:ℚ) - ((a*d-k:ℕ):ℚ)/d = (k:ℚ)/d := by
      rw [Nat.cast_sub hle]; push_cast; field_simp; ring
    exact eq ▸ sub_reach ha (row _ h3) (eq.symm ▸ pos)
end Reachable.Translation
#print axioms Reachable.Translation.sixth
