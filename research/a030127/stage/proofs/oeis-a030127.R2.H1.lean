import OMAReductions.R_oeis_a030127_R2

/-! A modulo-three first-denominator calculation for the even orders of Hanna's
Somos conjecture A030127. The unit initial block and geometric first half are
as in Hernandez Juan, *A Note on Somos Sequences*, §2.1. The shifted pairing
below is the additional argument. -/

namespace HannaSomosShift

private theorem evenOddSum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (k : ℕ) :
    ∑ j ∈ Finset.range (2*k), f j = ∑ j ∈ Finset.range k, (f (2*j) + f (2*j+1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [show 2*(k+1) = 2*k+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]; ac_rfl

/-- For an even half-order, `tail j` represents S(2n−1−j). The Z identity
is the Somos recurrence one step before the first possible failure. -/
theorem shifted_pair {k : ℕ} (tail front : ℕ → ZMod 3)
    (he : ∀ i ≤ k, front (2*i) = 0) (ho : ∀ i < k, front (2*i+1) = -1)
    (hz : tail 0 = ∑ j ∈ Finset.range (2*k), tail (j+1)*front j) :
    ∑ j ∈ Finset.range (2*k), tail j*front (j+1) = tail (2*k) := by
  rw [evenOddSum] at hz ⊢
  have h₁ : tail 0 = -(∑ i ∈ Finset.range k, tail (2*(i+1))) := by
    rw [hz, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [he i (by omega), ho i hi', show 2*i+1+1=2*(i+1) by omega]
    ring
  have h₂ : (∑ i ∈ Finset.range k, (tail (2*i)*front (2*i+1) + tail (2*i+1)*front (2*i+1+1))) =
      -(∑ i ∈ Finset.range k, tail (2*i)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [ho i hi', show 2*i+1+1=2*(i+1) by omega, he (i+1) (by omega)]
    ring
  rw [h₂]
  have H := Finset.sum_range_succ' (fun i => tail (2*i)) k
  rw [Finset.sum_range_succ, Nat.mul_zero, h₁] at H
  linear_combination -H

/-- The actual Somos indices through the middle of the first integer block. -/
theorem middle {h : ℕ} (hh : 0 < h) (h3 : (h : ZMod 3) = 0) (s : ℕ → ZMod 3)
    (init : ∀ i < 2*h, s i = 1)
    (rec : ∀ t ≤ h, s (2*h+t) = ∑ j ∈ Finset.range h,
      s (2*h+t-(j+1)) * s (t+(j+1))) :
    ∀ t ≤ h, s (2*h+t) = if t%2=0 then 0 else -1 := by
  have base : s (2*h) = 0 := by
    have hb := rec 0 (by omega)
    simp only [Nat.add_zero, Nat.zero_add] at hb
    calc
      s (2*h) = ∑ i ∈ Finset.range h, (1 : ZMod 3) := by
        rw [hb]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [init _ (by omega), init _ (by omega), one_mul]
      _ = 0 := by simpa using h3
  have lin (t : ℕ) (ht : t ≤ h) : s (2*h+t) = ∑ j ∈ Finset.range h, s (2*h+t-(j+1)) := by
    rw [rec t ht]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    by_cases hb : t+(j+1)<2*h
    · rw [init _ hb, mul_one]
    · rw [show 2*h+t-(j+1)=2*h by omega, base, zero_mul]
  have step (t : ℕ) (ht : t<h) : s (2*h+(t+1)) = 2*s (2*h+t)-1 := by
    have prev := lin t (by omega)
    have next := lin (t+1) (by omega)
    have lengthEq : h=h-1+1 := by omega
    rw [show Finset.range h=Finset.range (h-1+1) by rw [← lengthEq], Finset.sum_range_succ] at prev
    rw [show Finset.range h=Finset.range (h-1+1) by rw [← lengthEq], Finset.sum_range_succ'] at next
    rw [init (2*h+t-(h-1+1)) (by omega)] at prev
    simp only [show 2*h+(t+1)-(0+1)=2*h+t by omega,
      show ∀j:ℕ,2*h+(t+1)-(j+1+1)=2*h+t-(j+1) by intro;omega] at next
    linear_combination next-prev
  intro t
  induction t with
  | zero => intro;simpa using base
  | succ t ih =>
    intro ht
    rw [step t (by omega), ih (by omega)]
    split_ifs <;> first | omega | decide

/-- The first two stages cannot both have integer lifts in the case `3 ∣ 2k`.
The hypothesis `rec` comes simply from multiplying the original division by
its denominator, then reducing an integral prefix modulo 3. -/
theorem impossible_mod3 {k : ℕ} (hk : 0 < k) (h3 : ((2*k : ℕ) : ZMod 3) = 0)
    (s : ℕ → ZMod 3) (init : ∀ i < 4*k, s i = 1)
    (rec : ∀ m, 4*k ≤ m → m ≤ 8*k → s m * s (m-4*k) =
      ∑ j ∈ Finset.range (2*k), s (m-(j+1))*s (m-4*k+(j+1))) : False := by
  have hmid : ∀ j ≤ 2*k, s (4*k+j) = if j%2=0 then 0 else -1 := by
    have eqn : 2*(2*k)=4*k := by omega
    rw [← eqn] at init ⊢
    apply middle (by omega) h3 s init
    intro t ht
    rw [eqn]
    have rr := rec (4*k+t) (by omega) (by omega)
    simpa only [show 4*k+t-4*k=t by omega, init _ (by omega : t<2*(2*k)), mul_one] using rr
  let tail := fun j => s (8*k-1-j)
  let front := fun j => s (4*k+j)
  have he (i : ℕ) (hi : i ≤ k) : front (2*i) = 0 := by
    simp [front, hmid (2*i) (by omega)]
  have ho (i : ℕ) (hi : i < k) : front (2*i+1) = -1 := by
    simp [front, hmid (2*i+1) (by omega)]
  have hz : tail 0 = ∑ j ∈ Finset.range (2*k), tail (j+1)*front j := by
    have rr := rec (8*k-1) (by omega) (by omega)
    rw [init (8*k-1-4*k) (by omega), mul_one] at rr
    simpa only [tail, front, Nat.sub_zero,
      show ∀j:ℕ,8*k-1-4*k+(j+1)=4*k+j by intro;omega] using rr
  have hq := shifted_pair tail front he ho hz
  have rr := rec (8*k) (by omega) (by omega)
  rw [show 8*k-4*k=4*k by omega, show s (4*k)=0 by simpa using hmid 0 (by omega), mul_zero] at rr
  have q : (0:ZMod 3) = tail (2*k) := by
    rw [← hq, rr]
    apply Finset.sum_congr rfl
    intro j _
    simp [tail, front, show 8*k-1-j=8*k-(j+1) by omega]
  have hv := hmid (2*k-1) (by omega)
  rw [if_neg (by omega)] at hv
  have hn : tail (2*k) = -1 := by
    simpa only [tail, show 8*k-1-2*k=4*k+(2*k-1) by omega] using hv
  rw [hn] at q
  exact (by decide : ¬(0:ZMod 3) = -1) q


end HannaSomosShift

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

end HannaSomos.Obstruction
theorem OMA.solution : OMA.R_oeis_a030127_R2.H1 := by
  intro n hn h S init rec
  exact (HannaSomos.Obstruction.first_of_twelve_dvd hn h init rec).1
