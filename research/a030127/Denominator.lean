import Residue
import Common

namespace HannaSomos.Denominator

private theorem shift {R : Type*} [AddCommMonoid R] (h : ℕ) (f : ℕ → R) :
    ∑ j ∈ Finset.Icc 1 h, f j = ∑ i ∈ Finset.range h, f (i+1) := by
  have e : Finset.Icc 1 h = Finset.Ico 1 (h+1) := by ext; simp
  rw [e, Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

/-- For all orders whose half-order is divisible by three, determine the
numerator at twice the order, before cancellation, modulo three. -/
theorem first_numerator {n : ℕ} {S : ℕ → ℚ} (hn : 8 ≤ n) (h3 : 3 ∣ n/2)
    (init : ∀ i, i < n → S i = 1)
    (rec : ∀ m, n ≤ m → S m = (∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n)) :
    ∃ a : ℤ, S (2*n) * ((n/2 : ℕ) : ℚ) = a ∧
      (a : ZMod 3) = if 12 ∣ n then -1 else 0 := by
  have witness (i : ℕ) : ∃ z : ℤ, i < 2*n → S i=z := by
    by_cases hi : i < 2*n
    · obtain ⟨z,hz⟩ := Common.integral_before hn init rec i hi
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose z hz using witness
  let A (m : ℕ) := ∑ j ∈ Finset.range (n/2), z (m-(j+1))*z (m-n+(j+1))
  have castA (m : ℕ) (lo : n ≤ m) (hi : m ≤ 2*n) :
      S m * S (m-n) = (A m : ℚ) := by
    rw [(eq_div_iff (ne_of_gt (Common.positive hn init rec (m-n)))).mp (rec m lo),shift]
    simp only [A,Int.cast_sum,Int.cast_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have bound := Finset.mem_range.mp hj
    rw [hz _ (by omega : m-(j+1)<2*n),hz _ (by omega : m-n+(j+1)<2*n)]
  have hfirst : S n = ((n/2 : ℕ) : ℚ) := by
    rw [rec n le_rfl,Nat.sub_self,init 0 (by omega),div_one,shift]
    calc
      _ = ∑ _j ∈ Finset.range (n/2), (1:ℚ) := by
        apply Finset.sum_congr rfl
        intro j hj
        have bound := Finset.mem_range.mp hj
        rw [init _ (by omega : n-(j+1)<n),init _ (by omega : 0+(j+1)<n),one_mul]
      _ = _ := by simp
  refine ⟨A (2*n), ?_, ?_⟩
  · simpa only [show 2*n-n=n by omega,hfirst] using castA (2*n) (by omega) le_rfl
  let s (i : ℕ) : ZMod 3 := z i
  have seeded (i : ℕ) (hi : i<n) : s i=1 := by
    have eq : z i = 1 := by
      exact_mod_cast ((hz i (by omega)).symm.trans (init i hi))
    simp [s,eq]
  have dyn (m : ℕ) (lo : n ≤ m) (hi : m<2*n) :
      s m = ∑ j ∈ Finset.range (n/2), s (m-(j+1))*s (m-n+(j+1)) := by
    have he := castA m lo hi.le
    rw [hz m hi,init _ (by omega : m-n<n),mul_one] at he
    have iEq : z m = A m := by exact_mod_cast he
    simpa [s,A] using congrArg (Int.castRingHom (ZMod 3)) iEq
  obtain ⟨k,hk⟩ := h3
  have hzero : ((n/2 : ℕ) : ZMod 3)=0 := by rw [hk,Nat.cast_mul,show ((3:ℕ):ZMod 3)=0 by decide,zero_mul]
  have calcMod := Residue.numerator_mod_three (n:=n) (h:=n/2) (by omega) (by omega) (by omega) hzero s seeded dyn
  have eqv : (n/2%2=0 ∧ n=2*(n/2)) ↔ 12 ∣ n := by omega
  simpa [s,A,show 2*n-n=n by omega,eqv] using calcMod

#print axioms first_numerator
/-- At the other three eligible residues modulo twelve, a factor of three
cancels from the half-order denominator. -/
theorem cancels_three {n : ℕ} {S : ℕ → ℚ} (hn : 8 ≤ n) (h3 : 3 ∣ n/2) (exception : ¬ 12 ∣ n)
    (init : ∀ i, i < n → S i = 1)
    (rec : ∀ m, n ≤ m → S m = (∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n)) :
    ∃ b : ℤ, S (2*n) * ((n/2/3 : ℕ) : ℚ) = b := by
  obtain ⟨a,ha,hr⟩ := first_numerator hn h3 init rec
  rw [if_neg exception] at hr
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp hr
  refine ⟨b,?_⟩
  have hhalf : 3 * (n/2/3) = n/2 := by omega
  have hq : (3:ℚ)*((n/2/3 : ℕ):ℚ) = ((n/2 : ℕ):ℚ) := by exact_mod_cast hhalf
  rw [← hq,hb] at ha
  push_cast at ha
  linarith

#print axioms cancels_three
end HannaSomos.Denominator
