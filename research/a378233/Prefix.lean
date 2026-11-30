import KernelOrder
import Mathlib.NumberTheory.Bertrand

namespace PrimeGap378233
open OMA.S_oeis_a378233

/-- Find the first acceptable integer starting at i; `fuel` is a bound
on how many integers can be skipped. -/
def prefixScan (test : ℕ → Bool) (i : ℕ) : ℕ → ℕ
  | 0 => i
  | fuel+1 => if test i then i else prefixScan test (i+1) fuel

private theorem scan_spec {f : ℕ → Bool} {v : ℕ} (accept : f v = true)
    (least : ∀ t, f t = true → v ≤ t) (i m : ℕ) (lo : i ≤ v) (hi : v ≤ i+m) :
    prefixScan f i m = v := by
  induction m generalizing i with
  | zero => simp only [prefixScan]; omega
  | succ m ih =>
    by_cases hit : f i = true
    · have := least i hit
      simp [prefixScan,hit]; omega
    · have neq : i ≠ v := fun eq => hit (eq ▸ accept)
      simpa [prefixScan,hit] using ih (i+1) (by omega) (by omega)

def prefixSelector (x : ℕ) : ℕ :=
  let g := gpf x
  let misses := (Finset.range g).filter fun p => p.Prime ∧ ¬p ∣ x
  let lastGap := misses.sup id
  if lastGap=0 then prefixScan (fun p => decide (p.Prime ∧ ¬p ∣ x)) 0 (2*(g+1))
  else lastGap

theorem prefixSelector_eq {x : ℕ} (hx : 0<x) : prefixSelector x = thePrime x := by
  let G := (Finset.range (gpf x)).filter fun p => p.Prime ∧ ¬p ∣ x
  have mem {p} : p ∈ G ↔ p.Prime ∧ p < gpf x ∧ ¬p ∣ x := by
    simp [G,and_left_comm]
  change (if G.sup id=0 then _ else _) = thePrime x
  by_cases kernel : PrimorialKernel x
  · have empty : G.sup id=0 := by
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro p pm
      obtain ⟨prime,lt,absent⟩ := mem.mp pm
      have bound : gpf x ≤ p := by
        apply Finset.sup_le
        intro q qm
        by_contra! large
        exact absent (kernel p q prime (Nat.prime_of_mem_primeFactors qm) (by simpa using large.le)
          (Nat.dvd_of_mem_primeFactors qm))
      omega
    rw [if_pos empty]
    have least := kernel_isLeast hx kernel
    obtain ⟨q,hq,gt,le⟩ := Nat.exists_prime_lt_and_le_two_mul (gpf x+1) (by omega)
    have qmiss : ¬q ∣ x := fun d => by have := prime_factor_le_gpf hx hq d; omega
    apply scan_spec (by simpa using least.1)
      (fun t ht => least.2 (by simpa using ht)) _ _ (Nat.zero_le _)
    have := least.2 (show q ∈ _ from ⟨hq,qmiss⟩)
    omega
  · have greatest := gap_isGreatest hx kernel
    have eq : G.sup id = thePrime x := by
      exact le_antisymm (Finset.sup_le fun q m => greatest.2 (mem.mp m))
        (Finset.le_sup (f:=id) (mem.mpr greatest.1))
    have nz := (thePrime_spec hx).1.ne_zero
    rw [eq,if_neg nz]

def prefixNext (l : List ℕ) : ℕ :=
  let d := prefixSelector (l.getD 1 0 * l.getD 0 0)
  d * prefixScan (fun t => decide (0 < t ∧ d*t ∉ l)) 1 (l.foldr max 0+1)

private theorem prefix_mem_le {x : ℕ} {l : List ℕ} (mem : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at mem
  | cons b l ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact le_max_left _ _
    · exact (ih m).trans (le_max_right _ _)

theorem prefixNext_eq {l : List ℕ} (hx : 0 < l.getD 1 0 * l.getD 0 0) :
    prefixNext l = OMA.S_oeis_a378233.next l := by
  unfold prefixNext
  rw [prefixSelector_eq hx]
  let d := thePrime (l.getD 1 0 * l.getD 0 0)
  have dp : 0 < d := (thePrime_spec hx).1.pos
  have spec := next_min l dp
  obtain ⟨v,ev⟩ := spec.1.2.2
  have vp : 0 < v := Nat.pos_of_mul_pos_left (lt_of_lt_of_eq spec.1.1 ev)
  have fresh : d*v ∉ l := ev ▸ spec.1.2.1
  have test : decide (0 < v ∧ d*v ∉ l) = true := by simp [vp,fresh]
  let M := l.foldr max 0
  have small : v ≤ 1+(M+1) := by
    have gt : M < d*(M+1) := lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ dp)
    have b := spec.2 (show d*(M+1) ∈ _ from
      ⟨by omega,fun m => (Nat.not_le_of_lt gt) (prefix_mem_le m),dvd_mul_right ..⟩)
    have := Nat.le_of_mul_le_mul_left (ev ▸ b) dp
    omega
  have found := scan_spec (f:=fun t => decide (0<t ∧ d*t ∉ l)) test (fun t ht => by
    obtain ⟨tp,tm⟩ := of_decide_eq_true ht
    have lb := spec.2 (show d*t ∈ _ from ⟨Nat.mul_pos dp tp,tm,dvd_mul_right ..⟩)
    exact Nat.le_of_mul_le_mul_left (ev ▸ lb) dp) 1 (M+1) vp small
  exact (congrArg (d*·) found).trans ev.symm

def prefixTerms : ℕ → List ℕ
  | 0 => [2,1]
  | k+1 => let l := prefixTerms k; prefixNext l :: l

theorem prefixTerms_eq (k : ℕ) : prefixTerms k = terms k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prefixTerms,terms,ih]
    rw [prefixNext_eq]
    rw [(first_pair k).1,(first_pair k).2]
    exact Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega))

theorem prefix_value {i k : ℕ} (hi : 0 < i) (bound : i ≤ k+2) :
    (prefixTerms k).reverse.getD (i-1) 0 = a i := by
  rw [prefixTerms_eq,history_eq,List.reverse_reverse,List.getD_eq_getElem?_getD]
  simp [show i-1 < k+2 by omega,show i-1+1=i by omega]

end PrimeGap378233
#print axioms PrimeGap378233.prefix_value
