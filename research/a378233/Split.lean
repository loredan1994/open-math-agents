import KernelOrder
namespace PrimeGap378233
open OMA.S_oeis_a378233

theorem inject_on : Set.InjOn a (Set.Ici 1) := by
  intro i hi j hj e
  rcases lt_trichotomy i j with lt|eq|gt
  · exact False.elim (earlier_ne hi lt e)
  · exact eq
  · exact False.elim (earlier_ne hj gt e.symm)

theorem eventually_large (B : ℕ) : ∃ N, ∀ i ≥ N, B < a i := by
  have avoids (m : ℕ) : ∃ N : ℕ, ∀ i ≥ N, a i ≠ m := by
    by_cases hit : ∃ j, 1 ≤ j ∧ a j = m
    · obtain ⟨j,hj,rfl⟩ := hit
      exact ⟨j+1,fun i hi eq => earlier_ne hj (by omega) eq.symm⟩
    · exact ⟨1,fun i hi eq => hit ⟨i,hi,eq⟩⟩
  induction B with
  | zero => exact ⟨1,fun i hi => all_pos i hi⟩
  | succ b ih =>
    obtain ⟨N,hn⟩ := ih
    obtain ⟨M,hm⟩ := avoids (b+1)
    exact ⟨max M N,fun i hi => by have := hn i (by omega); have := hm i (by omega); omega⟩

end PrimeGap378233
namespace OMA.R_oeis_a378233_R1
open OMA.S_oeis_a378233 PrimeGap378233

/-- Every positive modulus divides sequence terms arbitrarily far out. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → ∀ N : ℕ, ∃ j > N, m ∣ a j

/-- Repeated appearances of multiples force the selection of a divisor
of the modulus arbitrarily late. -/
def H2 : Prop := ∀ m : ℕ, 1 < m → (∀ N : ℕ, ∃ j > N, m ∣ a j) →
  ∀ N : ℕ, ∃ k ≥ N, thePrime (a (k+1)*a (k+2)) ∣ m

/-- At the first selection of a still unused prime, each smaller prime
has already occurred as a term. -/
def H3 : Prop := ∀ k : ℕ, thePrime (a (k+1)*a (k+2)) ∉ terms k →
  ∀ p : ℕ, p.Prime → p < thePrime (a (k+1)*a (k+2)) → p ∈ terms k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a378233.main := by
  intro recur bridge prior
  constructor
  · refine ⟨fun i hi => all_pos i hi,inject_on,?_⟩
    intro m hm
    change 1 ≤ m at hm
    by_cases one : m=1
    · exact ⟨1,by decide,one ▸ a_one⟩
    obtain ⟨N,large⟩ := eventually_large m
    obtain ⟨k,hk,div⟩ := bridge m (by omega) (recur m hm) N
    have mem : m ∈ terms k := by
      by_contra absent
      have le := (output_spec k).2.2 (show m ∈ _ from ⟨hm,absent,div⟩)
      have lt := large (k+3) (by omega)
      omega
    obtain ⟨i,hi,_,eq⟩ := history_index mem
    exact ⟨i,hi,eq⟩
  · refine ⟨?_,fun _ _ hi lt eq => same_kernel_order hi lt eq⟩
    intro m n hm mn pm pn
    by_cases small : m ≤ 2
    · have two : m=2 := by
        by_contra neq
        obtain rfl : m=1 := by omega
        exact Nat.not_prime_one (by simpa only [a_one] using pm)
      rw [two,a_two]
      have neq := earlier_ne (m:=2) (by decide) (by omega : 2 < n)
      rw [a_two] at neq
      have := pn.two_le
      omega
    obtain ⟨k,rfl⟩ : ∃ k, m=k+3 := ⟨m-3,by omega⟩
    have spec := output_spec k
    have eq : pick k = a (k+3) := (Nat.prime_dvd_prime_iff_eq spec.1 pm).mp spec.2.1.2.2
    have unused : pick k ∉ terms k := eq ▸ spec.2.1.2.1
    by_contra! le
    have lt : a n < pick k := lt_of_le_of_ne (eq ▸ le) (eq ▸ (earlier_ne hm mn).symm)
    obtain ⟨i,hi,ib,ev⟩ := history_index (prior k unused _ pn lt)
    exact earlier_ne hi (by omega) ev
end OMA.R_oeis_a378233_R1
#print axioms OMA.R_oeis_a378233_R1.main
