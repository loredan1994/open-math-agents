import Mathlib

namespace HardinAxis
open Finset

/-- An axis of length m+1 reduces to its two end layers on either side and the middle. -/
theorem five {A : Type*} [AddCommMonoid A] {m : ℕ} (hm : 4 ≤ m) (g : ℕ → A)
    (middle : ∀ i, 2 ≤ i → i+2 ≤ m → g i=g 2) :
    ∑ i ∈ range (m+1), g i = g 0+g 1+(m-3) • g 2+g (m-1)+g m := by
  have eq : m+1=(2+(m-3))+2 := by omega
  rw [eq,sum_range_add,sum_range_add]
  have mid : ∑ k ∈ range (m-3), g (2+k)=(m-3) • g 2 := by
    trans ∑ _k ∈ range (m-3), g 2
    · apply sum_congr rfl
      intro k hk
      have h := mem_range.mp hk
      apply middle <;> omega
    · simp
  rw [mid]
  have h1 : 2+(m-3)=m-1 := by omega
  have h2 : m-1+1=m := by omega
  simp only [sum_range_succ,sum_range_zero,zero_add,add_zero,h2,h1,add_assoc]

/-- Truncate the off-board offsets before classifying valid positions. -/
theorem discard {A : Type*} [AddCommMonoid A] {m n : ℕ} (le : m ≤ n) (g : ℕ → A)
    (outside : ∀ i, m ≤ i → i < n → g i=0) :
    ∑ i ∈ range n, g i = ∑ i ∈ range m, g i := by
  have eq : n=m+(n-m) := by omega
  conv_lhs => rw [eq,sum_range_add]
  have h : ∑ k ∈ range (n-m), g (m+k)=0 := by
    apply sum_eq_zero
    intro k hk
    have h := mem_range.mp hk
    apply outside <;> omega
  rw [h,add_zero]

end HardinAxis
#print axioms HardinAxis.five
