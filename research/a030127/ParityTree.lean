import Mathlib

/-! Summing a finitely supported recurrence on positive binary indices. -/
namespace HannaSomos.ParityTree

private theorem pairs {R : Type*} [AddCommMonoid R] (f : ℕ → R) (k : ℕ) :
    ∑ j ∈ Finset.range (2*k), f j = ∑ j ∈ Finset.range k, (f (2*j) + f (2*j+1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [show 2*(k+1) = 2*k+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]; ac_rfl

theorem single_source {R : Type*} [AddCommGroup R] (W : ℕ → R) {M J : ℕ} (hJ : 0<J) (bound : J<M)
    (support : ∀ d, M≤d → W d=0) (v : R)
    (rec : ∀ d, 0<d → W d = W (2*d) + W (2*d+1) + if d=J then v else 0) :
    W 1 = v := by
  have h' (d : ℕ) :
      W d = W (2*d) + W (2*d+1) + (if d=J then v else 0) - (if d=0 then W 1 else 0) := by
    by_cases dz : d=0
    · subst d
      simp [Nat.ne_of_lt hJ]
    · simp [dz,rec d (by omega)]
  have sumH := Finset.sum_congr (s₁:=Finset.range M) rfl (fun d _ => h' d)
  have hT : ∑ d ∈ Finset.range (2*M), W d = ∑ d ∈ Finset.range M, W d := by
    rw [two_mul,Finset.sum_range_add]
    simp [support]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←pairs,hT] at sumH
  simp [Finset.mem_range,bound, show 0<M by omega] at sumH
  exact add_left_cancel ((eq_sub_iff_add_eq).mp sumH)

#print axioms single_source
end HannaSomos.ParityTree
