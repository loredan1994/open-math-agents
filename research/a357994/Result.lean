import Occurrence
import Even
namespace Sycamore357994
open OMA.S_oeis_a357994
theorem all_evens {m : ℕ} (hm : 0 < m) (h : 2 ∣ m) : ∃ j, 1 ≤ j ∧ a j = m :=
  all_evens_of_unbounded unbounded_prime_factor hm h
/-- With prime order and all even terms established, arbitrarily large
pure odd prime powers suffice for the full catalogue proposition. -/
theorem solution_of_odd_powers (powers : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ B : ℕ,
      ∃ i k : ℕ, 3 ≤ i ∧ B < p^k ∧ a i = p^k) : type_of% @OMA.S_oeis_a357994.main := by
  refine ⟨⟨fun _ hm => pos_term hm,fun _ hi _ hj e => positive_inj hi hj e,?_⟩,prime_order⟩
  exact PrimePermutation.Coverage.surj_of_odd_powers (by decide +kernel) selected_output sel_minimal
    (fun _ hm hd => all_evens hm hd) powers
end Sycamore357994
#print axioms Sycamore357994.all_evens
#print axioms Sycamore357994.solution_of_odd_powers
