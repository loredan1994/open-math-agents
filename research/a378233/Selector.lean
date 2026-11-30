import OMAStatements.S_oeis_a378233

/-! Arithmetic of the selector in David James Sycamore's A378233, with
numerical investigations by Michael De Vlieger. The registered statement
is due to Sudharsan Rajendiran. -/
namespace PrimeGap378233
open OMA.S_oeis_a378233

theorem prime_factor_le_gpf {x q : ℕ} (hx : 0 < x) (hq : q.Prime) (qx : q ∣ x) :
    q ≤ gpf x := Finset.le_sup (f:=id) (hq.mem_primeFactors qx hx.ne')

theorem kernel_isLeast {x : ℕ} (hx : 0 < x) (kernel : PrimorialKernel x) :
    IsLeast {p : ℕ | p.Prime ∧ ¬ p ∣ x} (thePrime x) := by
  obtain ⟨q,large,hq⟩ := Nat.exists_infinite_primes (x+1)
  have present : ({p : ℕ | p.Prime ∧ ¬p ∣ x} : Set ℕ).Nonempty :=
    ⟨q,hq,fun d => by have := Nat.le_of_dvd hx d; omega⟩
  rw [thePrime,if_pos kernel]
  exact ⟨Nat.sInf_mem present,fun _ mem => Nat.sInf_le mem⟩

theorem gap_isGreatest {x : ℕ} (hx : 0 < x) (gap : ¬PrimorialKernel x) :
    IsGreatest {p : ℕ | p.Prime ∧ p < gpf x ∧ ¬p ∣ x} (thePrime x) := by
  have nonempty : ({p : ℕ | p.Prime ∧ p < gpf x ∧ ¬p ∣ x} : Set ℕ).Nonempty := by
    unfold PrimorialKernel at gap
    push Not at gap
    obtain ⟨p,q,hp,hq,pq,qx,miss⟩ := gap
    have bound := prime_factor_le_gpf hx hq qx
    have ne : p ≠ q := fun eq => miss (eq ▸ qx)
    exact ⟨p,hp,by omega,miss⟩
  have bound : BddAbove {p : ℕ | p.Prime ∧ p < gpf x ∧ ¬p ∣ x} :=
    ⟨gpf x,fun _ m => m.2.1.le⟩
  rw [thePrime,if_neg gap]
  exact ⟨Nat.sSup_mem nonempty bound,fun _ mem => le_csSup bound mem⟩

theorem thePrime_spec {x : ℕ} (hx : 0 < x) : (thePrime x).Prime ∧ ¬thePrime x ∣ x := by
  by_cases kernel : PrimorialKernel x
  · exact (kernel_isLeast hx kernel).1
  · have mem := (gap_isGreatest hx kernel).1
    exact ⟨mem.1,mem.2.2⟩

theorem missing_le_thePrime {x p q : ℕ} (hx : 0 < x) (hp : p.Prime) (hq : q.Prime)
    (pq : p < q) (qx : q ∣ x) (px : ¬p ∣ x) : p ≤ thePrime x := by
  have gap : ¬ PrimorialKernel x := fun kernel => px (kernel p q hp hq pq.le qx)
  exact (gap_isGreatest hx gap).2 ⟨hp,lt_of_lt_of_le pq (prime_factor_le_gpf hx hq qx),px⟩

/-- A newly maximal factor selects its predecessor as soon as that
predecessor is missing from the two-term product. -/
theorem selects_predecessor {x p q : ℕ} (hx : 0 < x) (hp : p.Prime) (hq : q.Prime)
    (pq : p < q) (qx : q ∣ x) (px : ¬p ∣ x) (top : gpf x ≤ q)
    (neighbors : ∀ s : ℕ, s.Prime → s < q → s ≤ p) : thePrime x = p := by
  have gap : ¬PrimorialKernel x := fun kernel => px (kernel p q hp hq pq.le qx)
  have selected := (gap_isGreatest hx gap).1
  exact le_antisymm (neighbors _ selected.1 (lt_of_lt_of_le selected.2.1 top))
    (missing_le_thePrime hx hp hq pq qx px)

end PrimeGap378233
#print axioms PrimeGap378233.thePrime_spec
#print axioms PrimeGap378233.missing_le_thePrime
