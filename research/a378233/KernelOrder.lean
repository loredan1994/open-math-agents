import History
import Selector
namespace PrimeGap378233
open OMA.S_oeis_a378233

noncomputable def pick (k : ℕ) := thePrime (a (k+1)*a (k+2))

theorem next_min (l : List ℕ) (hp : 0 < thePrime (l.getD 1 0 * l.getD 0 0)) :
    IsLeast {m : ℕ | 0 < m ∧ m ∉ l ∧ thePrime (l.getD 1 0 * l.getD 0 0) ∣ m}
      (OMA.S_oeis_a378233.next l) := by
  let d := thePrime (l.getD 1 0 * l.getD 0 0)
  have bound : l.foldr max 0 < d*(l.foldr max 0+1) := by
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ hp)
  have miss : d*(l.foldr max 0+1) ∉ l := by
    intro mem
    have all_le (s : List ℕ) {z : ℕ} (hz : z ∈ s) : z ≤ s.foldr max 0 := by
      induction s with
      | nil => simp at hz
      | cons b s ih =>
        rcases List.mem_cons.mp hz with rfl|hm
        · exact le_max_left _ _
        · exact (ih hm).trans (le_max_right _ _)
    exact (not_lt_of_ge (all_le l mem)) bound
  have ne : ({m : ℕ | 0 < m ∧ m ∉ l ∧ d ∣ m} : Set ℕ).Nonempty :=
    ⟨_,Nat.mul_pos hp (by omega : 0 < l.foldr max 0+1),miss,dvd_mul_right ..⟩
  exact ⟨Nat.sInf_mem ne, fun _ hm => Nat.sInf_le hm⟩

theorem all_pos (n : ℕ) (hn : 0 < n) : 0 < a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 2
    · interval_cases n <;> simp_all
    obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
    have xp := Nat.mul_pos (ih (k+1) (by omega) (by omega)) (ih (k+2) (by omega) (by omega))
    have d := (thePrime_spec xp).1.pos
    rw [step_value]
    apply (next_min _ ?_).1.1
    simpa only [(first_pair k).1,(first_pair k).2] using d

theorem output_spec (k : ℕ) : (pick k).Prime ∧
    IsLeast {m : ℕ | 0 < m ∧ m ∉ terms k ∧ pick k ∣ m} (a (k+3)) := by
  have sel := (thePrime_spec (Nat.mul_pos (all_pos (k+1) (by omega)) (all_pos (k+2) (by omega)))).1
  refine ⟨sel,?_⟩
  rw [step_value]
  simpa only [pick,(first_pair k).1,(first_pair k).2] using
    next_min (terms k) (by simpa only [(first_pair k).1,(first_pair k).2] using sel.pos)

theorem earlier_ne {m n : ℕ} (hm : 0 < m) (mn : m < n) : a m ≠ a n := by
  by_cases small : n ≤ 2
  · obtain rfl : m=1 := by omega
    obtain rfl : n=2 := by omega
    decide
  obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
  exact fun eq => (output_spec k).2.1.2.1 (eq ▸ in_history hm (by omega : m ≤ k+2))

theorem same_kernel_order {m n : ℕ} (hm : 1 ≤ m) (mn : m < n)
    (eq : rad (a m) = rad (a n)) : a m < a n := by
  have hn := all_pos n (by omega)
  have ne := earlier_ne hm mn
  by_cases small : m ≤ 2
  · have one : a n ≠ 1 := by simpa using (earlier_ne (m:=1) (by decide) (by omega : 1 < n)).symm
    interval_cases m <;> simp_all <;> omega
  obtain ⟨k,rfl⟩ : ∃ k, m=k+3 := ⟨m-3,by omega⟩
  obtain ⟨prime,spec⟩ := output_spec k
  have dv : pick k ∣ rad (a (k+3)) :=
    Finset.dvd_prod_of_mem id (prime.mem_primeFactors spec.1.2.2 (all_pos _ (by omega)).ne')
  rw [eq] at dv
  have un : a n ∉ terms k := by
    intro mem
    obtain ⟨i,hi,b,ev⟩ := history_index mem
    exact earlier_ne hi (by omega) ev
  exact lt_of_le_of_ne (spec.2 ⟨hn,un,dv.trans (Nat.prod_primeFactors_dvd _)⟩) ne
end PrimeGap378233
#print axioms PrimeGap378233.same_kernel_order
