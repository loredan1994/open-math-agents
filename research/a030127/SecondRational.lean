import SecondOdd
import Common

/-! Second-denominator obstruction for Paul D. Hanna’s Somos conjecture.
The rational statement is Robertboy18’s formulation. The two denominator tests
were described on the desk by ordinarybob. The initial geometric block is
also described in Section 2.1 of Hernandez Juan, A Note on Somos Sequences. -/

namespace HannaSomos.Second

private theorem shift_sum {R : Type*} [AddCommMonoid R] (h : ℕ) (f : ℕ → R) :
    ∑ j ∈ Finset.Icc 1 h, f j = ∑ i ∈ Finset.range h, f (i+1) := by
  have e : Finset.Icc 1 h=Finset.Ico 1 (h+1) := by ext; simp
  rw [e,Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

/-- Reduction of an integer first block modulo three, including both candidate
indices when their rational terms are integers. -/
theorem odd_mod_lift {h n : ℕ} {S : ℕ → ℚ} (hh : 4 ≤ h)
    (ord : n=2*h+1)
    (init : ∀ i, i < n → S i=1)
    (rec : ∀ m, n ≤ m → S m=(∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n))
    (at0 : ∃ z : ℤ, S (2*n)=z) (at1 : ∃ z : ℤ, S (2*n+1)=z) :
    ∃ (s : ℕ → ZMod 3) (z : ℤ), (∀ i < n, s i=1) ∧ Rec s n h ∧
      S (2*n-1)=z ∧ s (2*n-1)=(z : ZMod 3) := by
  have hn : 8 ≤ n := by omega
  have before := HannaSomos.Common.integral_before hn init rec
  have all (i : ℕ) : ∃ z : ℤ, i ≤ 2*n+1 → S i=z := by
    by_cases hi : i < 2*n
    · obtain ⟨z,hz⟩ := before i hi
      exact ⟨z,fun _ => hz⟩
    by_cases eq : i=2*n
    · obtain ⟨z,hz⟩ := at0
      exact ⟨z,fun _ => eq ▸ hz⟩
    · obtain ⟨z,hz⟩ := at1
      exact ⟨z,fun bound => (show i=2*n+1 by omega) ▸ hz⟩
  choose z hz using all
  let s : ℕ → ZMod 3 := fun i => (z i : ZMod 3)
  have seeded (i : ℕ) (hi : i < n) : s i=1 := by
    have eq : z i=1 := by
      exact_mod_cast (show (z i : ℚ)=1 from (hz i (by omega)).symm.trans (init i hi))
    simp [s,eq]
  have zrec (m : ℕ) (lo : n ≤ m) (hi : m ≤ 2*n+1) :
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
  have modrec : Rec s n h := by
    intro m lo hi
    have eq := congrArg (Int.castRingHom (ZMod 3)) (zrec m lo hi)
    simpa [s,show n/2=h by omega] using eq
  exact ⟨s,_,seeded,modrec,hz _ (by omega),rfl⟩

/-- If both candidate terms are integers, the preceding term is a multiple of three. -/
theorem odd_second_rational {h n : ℕ} {S : ℕ → ℚ} (hh : 4 ≤ h)
    (ord : n=2*h+1) (res : (h:ZMod 3)=-1)
    (init : ∀ i, i < n → S i=1)
    (rec : ∀ m, n ≤ m → S m=(∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n))
    (at0 : ∃ z : ℤ, S (2*n)=z) (at1 : ∃ z : ℤ, S (2*n+1)=z) :
    ∃ z : ℤ, S (2*n-1)=z ∧ 3 ∣ z := by
  obtain ⟨s,z,seeded,modrec,hz,hcast⟩ := odd_mod_lift hh ord init rec at0 at1
  have zero := odd_second_obstruction hh ord res s seeded modrec
  exact ⟨z,hz, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hcast.symm.trans zero)⟩

/-- The catalogue conclusion for each order whose last integer in the first
block is nonzero modulo three. -/
theorem odd_second_conclusion {h n : ℕ} {S : ℕ → ℚ} (hh : 4 ≤ h)
    (ord : n=2*h+1) (res : (h:ZMod 3)=-1)
    (init : ∀ i, i < n → S i=1)
    (rec : ∀ m, n ≤ m → S m=(∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n))
    (last : ¬ ∃ z : ℤ, S (2*n-1)=z ∧ 3 ∣ z) :
    ∃ m : ℕ, (¬ ∃ z : ℤ, S m=z) ∧ (∀ i, i < m → ∃ z : ℤ, S i=z) ∧
      (Even m → m=2*n) ∧ (Odd m → m=2*n+1) := by
  have before := HannaSomos.Common.integral_before (by omega) init rec
  by_cases h0 : ∃ z : ℤ, S (2*n)=z
  · refine ⟨2*n+1,fun h1 => last (odd_second_rational hh ord res init rec h0 h1),?_,?_,fun _ => rfl⟩
    · intro i hi
      by_cases e : i=2*n
      · exact e ▸ h0
      · exact before i (by omega)
    · rintro ⟨v,hv⟩
      omega
  · refine ⟨2*n,h0,before,fun _ => rfl,?_⟩
    rintro ⟨v,hv⟩
    omega

#print axioms odd_second_rational
#print axioms odd_second_conclusion
end HannaSomos.Second
