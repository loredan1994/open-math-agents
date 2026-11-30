import Mathlib
namespace Reachable.IntegerSlice

/-- The two reduced denominators must agree if the sum is integral. -/
theorem add_criterion {a b c d : ℕ} (ab : Nat.Coprime a b) (cd : Nat.Coprime c d)
    (hb : 0 < b) : b*d ∣ a*d+c*b ↔ b = d ∧ b ∣ a+c := by
  constructor
  · intro h
    have h₁ := (dvd_mul_right b d).trans h
    have h₂ := (dvd_mul_left d b).trans h
    have bd : b ∣ d := ab.symm.dvd_of_dvd_mul_left
      ((Nat.dvd_add_iff_left (dvd_mul_left b c)).mpr h₁)
    have db : d ∣ b := cd.symm.dvd_of_dvd_mul_left
      ((Nat.dvd_add_iff_right (dvd_mul_left d a)).mpr h₂)
    have eq := Nat.dvd_antisymm bd db
    subst d
    rw [← Nat.add_mul] at h
    exact ⟨rfl,Nat.dvd_of_mul_dvd_mul_right hb h⟩
  · rintro ⟨rfl,h⟩
    rw [← Nat.add_mul]
    exact Nat.mul_dvd_mul h (dvd_refl _)

/-- Integrality of a product can be filtered by cross-divisibility before
any multiplication or deduplication. -/
theorem mul_criterion {a b c d : ℕ} (ab : Nat.Coprime a b) (cd : Nat.Coprime c d) :
    b*d ∣ a*c ↔ b ∣ c ∧ d ∣ a := by
  constructor
  · intro h
    exact ⟨ab.symm.dvd_of_dvd_mul_left ((dvd_mul_right b d).trans h),
      cd.symm.dvd_of_dvd_mul_right ((dvd_mul_left d b).trans h)⟩
  · rintro ⟨hc,ha⟩
    rw [Nat.mul_comm a c]
    exact Nat.mul_dvd_mul hc ha

theorem div_criterion {a b c d : ℕ} (ab : Nat.Coprime a b) (cd : Nat.Coprime c d) :
    b*c ∣ a*d ↔ b ∣ d ∧ c ∣ a := mul_criterion ab cd.symm

theorem sub_criterion {a b c d : ℕ} (ab : Nat.Coprime a b) (cd : Nat.Coprime c d)
    (hb : 0 < b) (order : c*b ≤ a*d) :
    b*d ∣ a*d-c*b ↔ b = d ∧ b ∣ a-c := by
  constructor
  · intro h
    have h₁ := (dvd_mul_right b d).trans h
    have h₂ := (dvd_mul_left d b).trans h
    have bd : b ∣ d := ab.symm.dvd_of_dvd_mul_left
      ((Nat.sub_add_cancel order) ▸ dvd_add h₁ (dvd_mul_left b c))
    have hdad := dvd_mul_left d a
    have db : d ∣ b := cd.symm.dvd_of_dvd_mul_left (by
      apply (Nat.dvd_add_iff_right h₂).mpr
      rwa [Nat.sub_add_cancel order])
    have eq := Nat.dvd_antisymm bd db
    subst d
    rw [← Nat.sub_mul] at h
    exact ⟨rfl,Nat.dvd_of_mul_dvd_mul_right hb h⟩
  · rintro ⟨rfl,h⟩
    rw [← Nat.sub_mul]
    exact Nat.mul_dvd_mul h (dvd_refl _)

end Reachable.IntegerSlice
#print axioms Reachable.IntegerSlice.add_criterion
#print axioms Reachable.IntegerSlice.mul_criterion
#print axioms Reachable.IntegerSlice.div_criterion
#print axioms Reachable.IntegerSlice.sub_criterion
