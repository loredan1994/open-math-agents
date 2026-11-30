import LagSelectors
import Monotone
import Drop
namespace Lag357992
open OMA.S_oeis_a357992

theorem recurrent {a : ℕ → ℕ} (h : IsSeq a) {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∃ n ≥ N, p ∈ newPrimes (a (n+1)) (a (n+2)) := by
  have mixed : ¬ ∃ M, ∀ i ≥ M, p ∣ a i := by
    intro tail
    apply Lagged.Monotone.no_eventually_empty h _ (nested_of_eventual_dvd h hp (eventually_above h) tail)
    intro B
    obtain ⟨q,bq,hq,i,hd⟩ := unbounded_prime_factor h B
    exact ⟨i,q,hq,bq,hd⟩
  obtain ⟨i,hi,yes,no⟩ := drops_of_mixed (p:=p) (a:=a) (fun M => by
    obtain ⟨j,hj,hd⟩ := unbounded_multiples h hp.pos M
    exact ⟨j,by omega,hd⟩) mixed (N+1)
  refine ⟨i-1,by omega,?_⟩
  rw [show i-1+1 = i by omega, show i-1+2 = i+1 by omega]
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,yes,(pos_term h _).ne'⟩,no⟩
end Lag357992
#print axioms Lag357992.recurrent
