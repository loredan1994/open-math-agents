import Unbounded
import Selection
namespace Sycamore357994
open OMA.S_oeis_a357994

theorem selected_output (i : ℕ) (hi : 3 ≤ i) :
    1 < sel i ∧ Squarefree (sel i) ∧ sel i ∣ a i :=
  ⟨(sel_spec hi).1,(sel_spec hi).2.1,sel_dvd hi⟩

theorem unbounded_prime_factor (B : ℕ) : ∃ p, B < p ∧ p.Prime ∧ ∃ i, 0 < i ∧ p ∣ a i :=
  unbounded_of_selectors sel selected_output sel_minimal B

theorem prime_occurs {p : ℕ} (hp : p.Prime) : ∃ j, 0 < j ∧ a j = p :=
  primes_appear_of_unbounded unbounded_prime_factor hp
end Sycamore357994
#print axioms Sycamore357994.prime_occurs
