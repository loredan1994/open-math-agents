import BirthOrder
namespace Lag357992
open OMA.S_oeis_a357992

/-- If the second carrier still contains the newly introduced prime p, its
other factors are old. Thus a prime larger than p cannot enter one place
after p, even when p's incoming selector is composite. -/
theorem no_larger_in_second_carrier {a : ℕ → ℕ} (h : IsSeq a) {n p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (b : birth h p hp = n+3)
    (shape : a (n+4) = sel a h (n+1) * p) : ¬ q ∣ a (n+4) := by
  intro hd
  rw [shape] at hd
  rcases hq.dvd_mul.mp hd with ds|dp
  · have sd := (sel_spec h (n+1)).2.2.1
    have early := birth_le h hq (ds.trans sd)
    have ord := birth_strict h hp hq pq
    omega
  · exact pq.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp dp).symm

/-- A delay of four is harmless if no larger prime was introduced in the
immediately following term. Any such larger prime needs two additional
positions from its own first appearance as a factor. -/
theorem before_larger_of_window {a : ℕ → ℕ} (h : IsSeq a) {p q i j : ℕ}
    (hp : p.Prime) (hq : q.Prime) (pq : p < q) (q5 : 5 ≤ q) (ei : a i = p) (ej : a j = q)
    (window : i ≤ birth h p hp + 3 ∨ (i ≤ birth h p hp + 4 ∧ ¬q ∣ a (birth h p hp + 1))) :
    i < j := by
  have ord := birth_strict h hp hq pq
  have lower := birth_lag_lower h hq q5 ej
  have ne : i ≠ j := by rintro rfl; omega
  rcases window with short | ⟨late,absent⟩
  · omega
  · have sep : birth h q hq ≠ birth h p hp + 1 := by
      intro eq
      exact absent (eq ▸ birth_div h q hq)
    omega
end Lag357992
#print axioms Lag357992.before_larger_of_window
