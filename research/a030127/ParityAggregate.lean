import ParityWeighted

/-! Cancellation with alternating depth in the positive binary tree. -/
namespace HannaSomos.ParityAggregate

def weight (k : ℕ) : ZMod 4 := (-1)^k.log2

theorem weights (d : ℕ) (hd : 0<d) :
    weight (2*d) = -weight d ∧ weight (2*d+1) = -weight d := by
  have oddDepth : (2*d+1).log2=d.log2+1 := by
    rw [Nat.log2_def]
    split <;> first | omega | rw [show (2*d+1)/2=d by omega]
  simp [weight, Nat.log2_two_mul (by omega : d≠0),oddDepth,pow_succ]

private theorem pairs {R : Type*} [AddCommMonoid R] (f : ℕ → R) (k : ℕ) :
    ∑ j ∈ Finset.range (2*k), f j = ∑ j ∈ Finset.range k, (f (2*j) + f (2*j+1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [show 2*(k+1) = 2*k+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]; ac_rfl

theorem signed_sum (W B : ℕ → ZMod 4) {M : ℕ} (hm : 0<M)
    (support : ∀ d, M≤d → W d=0)
    (rec : ∀ d, 0<d → W d+W (2*d)+W (2*d+1)=B d) :
    W 1 = ∑ j ∈ Finset.range (M-1), weight (j+1)*B (j+1) := by
  let A := fun i => weight i * W i
  have recA (d : ℕ) (pos : 0<d) :
      A d=A (2*d)+A (2*d+1)+weight d*B d := by
    obtain ⟨w0,w1⟩ := weights d pos
    dsimp [A]
    rw [w0,w1,←rec d pos]
    ring
  have eq (d : ℕ) : A d=A (2*d)+A (2*d+1)+
      (if d=0 then 0 else weight d*B d)-(if d=0 then A 1 else 0) := by
    by_cases ez : d=0
    · subst d;simp
    · simpa [ez] using recA d (by omega)
  have sums := Finset.sum_congr (s₁:=Finset.range M) rfl (fun d _ => eq d)
  have eqA : ∑ j ∈ Finset.range (2*M), A j = ∑ j ∈ Finset.range M,A j := by
    rw [two_mul,Finset.sum_range_add]
    simp [A,support]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←pairs,eqA] at sums
  simp [hm] at sums
  have e : A 1 = ∑ i ∈ Finset.range M, if i=0 then 0 else weight i*B i :=
    add_left_cancel ((eq_sub_iff_add_eq).mp sums)
  rw [show M=M-1+1 by omega,Finset.sum_range_succ'] at e
  simpa [A,weight,show Nat.log2 1 = 0 from rfl] using e

#print axioms signed_sum
end HannaSomos.ParityAggregate
