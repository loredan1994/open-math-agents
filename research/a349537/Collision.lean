import OMAStatements.S_oeis_a349537
namespace Sun349537
open OMA.S_oeis_a349537

def value (x : ℕ) := 33 * x^2 * (x^3+1)
def slope (x : ℕ) := 33*x*(5*x^3+2)

theorem taylor (x h : ℕ) :
    value (x+h) = value x + h*slope x + h^2 *
      (33*(10*x^3 + 10*x^2*h + 5*x*h^2 + h^3 + 1)) := by
  unfold value slope
  ring

/-- A repeated prime-power factor supplies an explicit forbidden pair whenever
the reduced derivative vanishes at the initial index. -/
theorem critical_collision {d h x : ℕ} (dh : d ∣ h) (ds : d ∣ slope x) :
    value x ≡ value (x+h) [MOD d*h] := by
  obtain ⟨c,hc⟩ := dh
  obtain ⟨b,hb⟩ := ds
  rw [taylor, hb]
  have eq : ∀ z : ℕ, value x + h*(d*b) + h^2*z = value x + (b+c*z)*(d*h) := by
    intro z
    rw [hc]
    ring
  rw [eq]
  simp [Nat.ModEq]

theorem admissible_before_critical {n d h x : ℕ} (adm : IsAdmissible n (d*h))
    (hx : 0 < x) (hh : 0 < h) (dh : d ∣ h) (ds : d ∣ slope x) : n < x+h := by
  by_contra! bad
  exact adm.2 x (x+h) hx (by omega) bad (critical_collision dh ds)

theorem square_bound {n h : ℕ} (hh : 0 < h) (adm : IsAdmissible n (h*h)) : n < 2*h := by
  have hs : h ∣ slope h := by unfold slope; exact dvd_mul_of_dvd_left (dvd_mul_left h 33) _
  simpa [two_mul] using admissible_before_critical adm hh hh (dvd_refl h) hs

theorem admissible_mono {s n m : ℕ} (hs : s ≤ n) (ha : IsAdmissible n m) :
    IsAdmissible s m :=
  ⟨ha.1, fun i j hi hij hj => ha.2 i j hi hij (hj.trans hs)⟩

/-- One pair at modulus m and one smaller successful prefix rule out m for
every prefix length, including larger lengths than the tested interval. -/
theorem exclude_modulus {m p i j : ℕ} (hp : p < m) (hi : 0 < i) (hij : i < j)
    (hit : value i ≡ value j [MOD m]) (prev : IsAdmissible (j-1) p) :
    ∀ n, ¬ IsLeast {t | IsAdmissible n t} m := by
  intro n hm
  by_cases h : j ≤ n
  · exact hm.1.2 i j hi hij h hit
  · exact (Nat.not_le_of_gt hp) (hm.2 (admissible_mono (by omega) prev))

end Sun349537
#print axioms Sun349537.admissible_before_critical
#print axioms Sun349537.square_bound

#print axioms Sun349537.exclude_modulus
