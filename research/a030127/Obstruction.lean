import Common
import HannaSomosShift

/-! The denominator obstruction at twice the order for Somos orders divisible
by 12. The initial geometric block is used in the paper of Hernandez Juan,
*A Note on Somos Sequences* (2026). The modulo-three shifted pairing is the
additional argument from HannaSomosShift. The recurrence here is the catalogue's
rational recurrence, formalized by Robertboy18 from Paul D. Hanna's conjecture. -/
namespace HannaSomos.Obstruction

private theorem shift_sum {R : Type*} [AddCommMonoid R] (h : ℕ) (f : ℕ → R) :
    ∑ j ∈ Finset.Icc 1 h, f j = ∑ i ∈ Finset.range h, f (i+1) := by
  have e : Finset.Icc 1 h=Finset.Ico 1 (h+1) := by ext; simp
  rw [e,Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

/-- Every admissible rational Somos sequence of order divisible by twelve
first leaves the integers at index exactly twice its order. -/
theorem first_of_twelve_dvd {n : ℕ} {S : ℕ → ℚ} (hn : 8 ≤ n) (h12 : 12 ∣ n)
    (init : ∀ i, i < n → S i=1)
    (rec : ∀ m, n ≤ m → S m=(∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n)) :
    (¬ ∃ z : ℤ, S (2*n)=z) ∧ (∀ i, i < 2*n → ∃ z : ℤ, S i=z) := by
  have before := HannaSomos.Common.integral_before hn init rec
  refine ⟨?_,before⟩
  intro last
  have all (i : ℕ) : ∃ z : ℤ, i ≤ 2*n → S i=z := by
    by_cases hi : i < 2*n
    · obtain ⟨z,hz⟩ := before i hi
      exact ⟨z,fun _ => hz⟩
    · obtain ⟨z,hz⟩ := last
      exact ⟨z,fun bound => (show i=2*n by omega) ▸ hz⟩
  choose z hz using all
  let s : ℕ → ZMod 3 := fun i => (z i : ZMod 3)
  have seeded (i : ℕ) (hi : i < n) : s i=1 := by
    have eq : z i=1 := by
      exact_mod_cast (show (z i : ℚ)=1 from (hz i (by omega)).symm.trans (init i hi))
    simp [s,eq]
  have zrec (m : ℕ) (lo : n ≤ m) (hi : m ≤ 2*n) :
      z m * z (m-n) = ∑ j ∈ Finset.range (n/2), z (m-(j+1))*z (m-n+(j+1)) := by
    have denom : S (m-n) ≠ 0 := ne_of_gt (HannaSomos.Common.positive hn init rec (m-n))
    have qeq : (z m : ℚ) * (z (m-n) : ℚ) = ∑ j ∈ Finset.range (n/2),
        (z (m-(j+1)) : ℚ)*(z (m-n+(j+1)) : ℚ) := by
      calc
        _ = S m*S (m-n) := by rw [hz m hi, hz (m-n) (by omega)]
        _ = ∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j) := (eq_div_iff denom).mp (rec m lo)
        _ = _ := by
          rw [shift_sum]
          apply Finset.sum_congr rfl
          intro j hj
          have lim := Finset.mem_range.mp hj
          rw [hz (m-(j+1)) (by omega),hz (m-n+(j+1)) (by omega)]
    exact_mod_cast qeq
  obtain ⟨t,ht⟩ := h12
  have size : 4*(3*t)=n := by omega
  have twice : 8*(3*t)=2*n := by omega
  have half : 2*(3*t)=n/2 := by omega
  have h3 : ((2*(3*t) : ℕ): ZMod 3)=0 := by
    push_cast
    rw [show (3 : ZMod 3) = 0 by decide]
    ring
  apply HannaSomosShift.impossible_mod3 (k:=3*t) (by omega) h3 s
  · simpa only [size] using seeded
  · intro m lo hi
    rw [size] at lo ⊢
    rw [twice] at hi
    rw [half]
    have eq := congrArg (Int.castRingHom (ZMod 3)) (zrec m lo hi)
    simpa [s] using eq

#print axioms first_of_twelve_dvd
end HannaSomos.Obstruction
