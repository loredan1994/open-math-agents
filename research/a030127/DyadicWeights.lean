import Statement

namespace HannaSomos.Weights

/-- The parity of the number of ones in the binary expansion, in ZMod 3. -/
private def t (k : ℕ) : ZMod 3 :=
  if hz : k=0 then 0 else if k%2=0 then t (k/2) else 1-t (k/2)
termination_by k
decreasing_by all_goals omega

private theorem t0 : t 0=0 := by rw [t]; simp
private theorem te (k : ℕ) : t (2*k)=t k := by
  by_cases hz : k=0
  · simp [hz]
  · conv_lhs => rw [t]
    simp [show 2*k≠0 by omega]
private theorem to_ (k : ℕ) : t (2*k+1)=1-t k := by
  conv_lhs => rw [t]
  simp [show (2*k+1)/2=k by omega]
private theorem t01 (k : ℕ) : t k=0 ∨ t k=1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hz : k=0
    · simp [hz,t0]
    · have p := ih (k/2) (by omega)
      rw [t,dif_neg hz]
      split <;> rcases p with hp|hp <;> simp [hp]

private def w (k : ℕ) : ZMod 3 := t k - t (k-1)
private theorem w0 : w 0=0 := by simp [w]
private theorem w1 : w 1=1 := by
  have h := to_ 0
  simpa [w,t0] using (show t 1=1 by simpa [t0] using h)
private theorem we (k : ℕ) :
    w (2*k+1)+w (2*k+2)=w (k+1) := by
  unfold w
  rw [show 2*k+1-1=2*k by omega,show 2*k+2-1=2*k+1 by omega,
    show 2*k+2=2*(k+1) by omega,te,te,Nat.add_sub_cancel]
  ring
private theorem wo (k : ℕ) :
    w (2*k+2)+w (2*k+3)= -w (k+1) := by
  unfold w
  rw [show 2*k+2-1=2*k+1 by omega,show 2*k+3-1=2*k+2 by omega,
    show 2*k+3=2*(k+1)+1 by omega,to_,to_,Nat.add_sub_cancel]
  ring

private theorem pair (f : ℕ → ZMod 3) (h : ℕ) :
    (∑ k ∈ Finset.range (2*h+1), (w k+w (k+1))*f (k+1)) =
      f 1 + ∑ k ∈ Finset.range h, w (k+1)*(f (2*(k+1))-f (2*(k+1)+1)) := by
  induction h with
  | zero => simp [w0,w1]
  | succ h ih =>
    rw [show 2*(h+1)+1=(2*h+1+1)+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,
      ih,Finset.sum_range_succ]
    rw [we,wo,show 2*(h+1)=2*h+2 by omega]
    ring

private theorem byparts (f : ℕ → ZMod 3) (m : ℕ) :
    (∑ k ∈ Finset.range m, w (k+1)*(f (k+1)+f (k+2))) =
    (∑ k ∈ Finset.range m, (w k+w (k+1))*f (k+1))+w m*f (m+1) := by
  induction m with
  | zero => simp [w0]
  | succ m ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]; ring

private theorem total (h : ℕ) : (∑ k ∈ Finset.range h, w (k+1))=t h := by
  induction h with
  | zero => simp [t0]
  | succ h ih => rw [Finset.sum_range_succ,ih]; simp [w]

theorem dyadic_terminal {h : ℕ} (f : ℕ → ZMod 3)
    (zero : ∀ k, h<k → f k=0)
    (rec : ∀ k, 1≤k → k≤h → f k+f (k+1) = -1 + f (2*k) - f (2*k+1)) :
    f 1=0 ∨ f 1= -1 := by
  let g := fun k => w (k+1)*(f (k+1)+f (k+2))
  have extSum : (∑ k ∈ Finset.range h, g k) = ∑ k ∈ Finset.range (2*h+1), g k := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hk
    have bound : h≤k := by simpa using hk
    simp [g,zero (k+1) (by omega),zero (k+2) (by omega)]
  have left : (∑ k ∈ Finset.range h, g k) =
      -(t h)+∑ k ∈ Finset.range h, w (k+1)*(f (2*(k+1))-f (2*(k+1)+1)) := by
    rw [←total,←Finset.sum_neg_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have bound := Finset.mem_range.mp hk
    dsimp [g]
    rw [rec (k+1) (by omega) (by omega)]
    ring
  have right := byparts f (2*h+1)
  rw [pair,zero (2*h+1+1) (by omega),mul_zero,add_zero] at right
  change (∑ k ∈ Finset.range (2*h+1), g k)=_ at right
  rw [←extSum,left] at right
  have eq := add_right_cancel right
  rcases t01 h with he|he <;> simp [he] at eq <;> tauto

#print axioms dyadic_terminal
end HannaSomos.Weights
