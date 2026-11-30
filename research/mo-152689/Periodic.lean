import Mathlib

namespace SquareAverages

def Good (K : ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ K →
    ∃ m : ℤ, ∑ i ∈ Finset.range k, a (n+i) = k * m^2

def block (a : ℕ → ℤ) (n k : ℕ) : ℤ := ∑ i ∈ Finset.range k, a (n+i)

theorem repeats {a : ℕ → ℤ} {d : ℕ} (h : ∀ n, a (n+d) = a n) (n q : ℕ) :
    a (n+q*d) = a n := by
  induction q with
  | zero => simp
  | succ q ih => simpa [Nat.succ_mul, ← Nat.add_assoc] using (h (n+q*d)).trans ih

theorem periodic_block {a : ℕ → ℤ} {d : ℕ} (h : ∀ n, a (n+d) = a n) (n q : ℕ) :
    block a n (q*d) = q * block a n d := by
  induction q with
  | zero => simp [block]
  | succ q ih =>
    simp only [block, Nat.succ_mul, Finset.sum_range_add] at *
    have shift (i : ℕ) : a (n+(q*d+i)) = a (n+i) := by
      convert repeats h (n+i) q using 1 <;> ring_nf
    simp only [shift, ih, Nat.cast_succ]
    ring

theorem linear_square {a : ℕ → ℤ} {d K : ℕ} (h : ∀ n, a (n+d) = a n)
    (good : Good K a) (n q : ℕ) (hk : q*d+1 ≤ K) :
    ∃ m : ℤ, ((q*d+1 : ℕ) : ℤ) * m^2 = q * block a n d + a n := by
  obtain ⟨m, hm⟩ := good n (q*d+1) (by omega) hk
  refine ⟨m, hm.symm.trans ?_⟩
  rw [Finset.sum_range_succ, repeats h]
  exact congrArg (· + a n) (periodic_block h n q)

-- Fermat's classical four-square theorem is an explicit hypothesis.
def FermatFour : Prop := ∀ w x y z : ℤ, w^2 + y^2 = 2*x^2 →
  x^2 + z^2 = 2*y^2 → w^2 = x^2

def cutoff (d : ℕ) := (1+d)*(1+2*d)*(1+3*d)

theorem period_rigidity (four : FermatFour) {a : ℕ → ℤ} {d : ℕ} (hd : 0 < d)
    (h : ∀ n, a (n+d) = a n) (good : Good (cutoff d) a) (n : ℕ) :
    (d : ℤ) * a n = block a n d := by
  let q0 := 6+11*d+6*d^2
  let q1 := 5+6*d
  let q2 := 4+3*d
  let q3 := 3+2*d
  obtain ⟨w, hw⟩ := linear_square h good n q0 (by dsimp [q0, cutoff]; nlinarith)
  obtain ⟨x, hx⟩ := linear_square h good n q1 (by dsimp [q1, cutoff]; nlinarith [Nat.zero_le (d^3)])
  obtain ⟨y, hy⟩ := linear_square h good n q2 (by dsimp [q2, cutoff]; nlinarith [Nat.zero_le (d^3), Nat.zero_le (d^2)])
  obtain ⟨z, hz⟩ := linear_square h good n q3 (by dsimp [q3, cutoff]; nlinarith [Nat.zero_le (d^3), Nat.zero_le (d^2)])
  simp only [q0,q1,q2,q3,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at hw hx hy hz
  have kpos : 0 < (1+(d:ℤ))*(1+2*d)*(1+3*d) := by positivity
  have first : w^2+y^2=2*x^2 := by
    apply mul_left_cancel₀ (ne_of_gt kpos)
    linear_combination hw + (1+2*(d:ℤ))*hy - 2*(1+(d:ℤ))*hx
  have second : x^2+z^2=2*y^2 := by
    apply mul_left_cancel₀ (ne_of_gt kpos)
    linear_combination (1+(d:ℤ))*hx + (1+3*(d:ℤ))*hz - 2*(1+2*(d:ℤ))*hy
  have same := four w x y z first second
  linear_combination hw - (1+(d:ℤ))*hx - ((1+(d:ℤ))*(1+2*d)*(1+3*d))*same

theorem periodic_constant (four : FermatFour) {a : ℕ → ℤ} {d : ℕ} (hd : 0 < d)
    (h : ∀ n, a (n+d) = a n) (good : Good (cutoff d) a) (n : ℕ) : a n = a 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have slide : block a (n+1) d = block a n d := by
      have hsum := Finset.sum_range_succ' (fun i => a (n+i)) d
      rw [Finset.sum_range_succ] at hsum
      simp only [Nat.add_zero, h n] at hsum
      unfold block
      simpa only [← Nat.add_assoc, Nat.add_right_comm n 1] using (show
        ∑ i ∈ Finset.range d, a (n+(i+1)) = ∑ i ∈ Finset.range d, a (n+i) by omega)
    have h1 := period_rigidity four hd h good (n+1)
    have h0 := period_rigidity four hd h good n
    rw [slide, ← h0] at h1
    exact (mul_left_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hd) : (d:ℤ) ≠ 0) h1).trans ih

#print axioms periodic_constant
end SquareAverages
