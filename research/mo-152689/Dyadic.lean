import Contraction

namespace SquareAverages

theorem period_two_three (b : ℕ → ℤ) (per : ∀ n, b (n+2)=b n) (g : Good 3 b)
    (n : ℕ) : b n = b 0 := by
  obtain ⟨w,hw⟩ := g 0 1 (by decide) (by decide)
  obtain ⟨x,hx⟩ := g 0 3 (by decide) (by decide)
  obtain ⟨y,hy⟩ := g 1 3 (by decide) (by decide)
  obtain ⟨z,hz⟩ := g 1 1 (by decide) (by decide)
  have b2 : b 2 = b 0 := per 0
  have b3 : b 3 = b 1 := per 1
  norm_num [Finset.sum_range_succ,b2,b3] at hw hx hy hz
  have h := fermatFour_proved w x y z (by omega) (by omega)
  have h01 : b 1 = b 0 := by omega
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => exact h01
  | more n ih _ => exact (per n).trans ih

theorem halve_period {a : ℕ → ℤ} {r K : ℕ} (hr : 0<r) (good : Good K a)
    (per : ∀ i, a (i+2*r)=a i) (cap : 3*r ≤ K) : ∀ i, a (i+r) = a i :=
  contract (by decide : 0<2) hr (by decide : 0<3) per good cap period_two_three

theorem dyadic (t : ℕ) (a : ℕ → ℤ) (per : ∀ i, a (i+2^(t+1))=a i)
    (good : Good (3*2^t) a) (n : ℕ) : a n = a 0 := by
  induction t with
  | zero =>
    exact period_two_three a (by simpa using per) (by simpa using good) n
  | succ t ih =>
    apply ih
    · exact halve_period (by positivity : 0 < 2^(t+1)) good (by simpa [pow_succ, Nat.mul_comm] using per) (by rfl)
    · intro s k hk cap
      apply good s k hk
      rw [pow_succ]
      omega

#print axioms period_two_three
#print axioms halve_period
#print axioms dyadic
end SquareAverages
