import Prefix

namespace PrimeGap378233
open OMA.S_oeis_a378233
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def certified72 : List ℕ := [1,2,3,5,4,6,10,7,9,15,8,14,20,12,21,25,16,18,30,28,11,35,24,22,42,40,33,49,45,26,44,56,50,27,63,55,32,70,36,66,77,60,13,88,84,65,99,91,75,110,98,39,121,105,34,52,132,112,80,48,119,78,143,126,85,104,154,90,117,165,133,17]

private def snapshot72 (k : ℕ) : List ℕ := (certified72.take (k+2)).reverse

private theorem traceStep : ∀ j : Fin 70,
    prefixNext (snapshot72 j.val) :: snapshot72 j.val = snapshot72 (j.val+1) := by
  decide +kernel

private theorem trace_agrees (k : ℕ) (hk : k ≤ 70) : prefixTerms k = snapshot72 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change prefixNext (prefixTerms k) :: prefixTerms k = _
    rw [ih (by omega)]
    exact traceStep ⟨k,by omega⟩

theorem certified72_value {i : ℕ} (hi : 0 < i) (b : i ≤ 72) :
    a i = certified72.getD (i-1) 0 := by
  rw [← prefix_value (k:=70) hi b,trace_agrees 70 (by decide)]
  rfl

def smallPrimeTable : List (ℕ × ℕ) := [(2, 2), (3, 3), (4, 5), (8, 7), (21, 11), (43, 13), (72, 17)]

theorem prime_positions_to_72 {i : ℕ} (hi : 0 < i) (b : i ≤ 72) :
    (a i).Prime ↔ (i,a i) ∈ smallPrimeTable := by
  have cert : ∀ j : Fin 73, (certified72.getD (j.val-1) 0).Prime ↔
      (j.val,certified72.getD (j.val-1) 0) ∈ smallPrimeTable := by decide +kernel
  rw [certified72_value hi b]
  exact cert ⟨i,by omega⟩

/-- All prime terms of value at most 17 occur by the 72nd term. -/
theorem small_prime_index {i : ℕ} (_hi : 0 < i) (prime : (a i).Prime) (small : a i ≤ 17) :
    i ≤ 72 := by
  have cert : ∀ v : Fin 18, v.val.Prime →
      ∃ j : Fin 73, 0 < j.val ∧ certified72.getD (j.val-1) 0 = v.val := by decide +kernel
  obtain ⟨j,pos,eq⟩ := cert ⟨a i,by omega⟩ prime
  by_contra! large
  exact earlier_ne pos (show j.val < i by omega)
    ((certified72_value pos (by omega)).trans eq)

/-- The increasing-order conjunct is fully settled whenever the smaller
prime is at most 17, including comparisons to arbitrarily late primes. -/
theorem small_prime_order {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (pi : (a i).Prime)
    (pj : (a j).Prime) (small : a i ≤ 17) (lt : a i < a j) : i < j := by
  have i72 := small_prime_index hi pi small
  by_cases j72 : j ≤ 72
  · have cmp : ∀ x ∈ smallPrimeTable, ∀ y ∈ smallPrimeTable, x.2 < y.2 → x.1 < y.1 := by
      decide +kernel
    exact cmp (i,a i) ((prime_positions_to_72 hi i72).mp pi)
      (j,a j) ((prime_positions_to_72 hj j72).mp pj) lt
  · omega

theorem prime_13_and_17 : a 43 = 13 ∧ a 72 = 17 := by
  rw [certified72_value (i:=43) (by decide) (by decide),
    certified72_value (i:=72) (by decide) (by decide)]
  decide +kernel

/-- First occurrences as factors. For 13 the term precedes the first 17
factor, whereas the term 17 immediately follows the first 19 factor. -/
theorem early_factor_positions {p j : ℕ}
    (row : (p,j) ∈ ([(13,30),(17,55),(19,71)] : List (ℕ × ℕ))) :
    p ∣ a j ∧ ∀ i, 0 < i → i < j → ¬p ∣ a i := by
  have cert : ∀ t ∈ ([(13,30),(17,55),(19,71)] : List (ℕ × ℕ)),
      0 < t.2 ∧ t.2 ≤ 72 ∧ t.1 ∣ certified72.getD (t.2-1) 0 ∧
      ∀ i : Fin 73, 0 < i.val → i.val < t.2 → ¬t.1 ∣ certified72.getD (i.val-1) 0 := by
    decide +kernel
  obtain ⟨pos,b,div,early⟩ := cert (p,j) row
  change 0 < j at pos
  change j ≤ 72 at b
  refine ⟨(certified72_value pos b) ▸ div,?_⟩
  intro i hi lt
  rw [certified72_value hi (by omega)]
  exact early ⟨i,by omega⟩ hi lt

end PrimeGap378233
#print axioms PrimeGap378233.prime_positions_to_72
#print axioms PrimeGap378233.small_prime_order
