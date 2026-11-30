import NextPrimeOrder
import ConsecutiveOrder
import Window
import Split

namespace Lag357992
open OMA.S_oeis_a357992
variable {a : ℕ → ℕ}

private theorem record_position (h : IsSeq a) {p : ℕ} (hp : p.Prime) (big : 5 ≤ p) :
    ∃ n, birth h p hp = n+3 ∧ (∀ k ≤ n+2, ¬p ∣ a k) ∧ p ∣ a (n+3) := by
  have hd := birth_div h p hp
  let b := birth h p hp
  have bd : 3 ≤ b := by
    by_contra! sm
    have bound : p ≤ a b := Nat.le_of_dvd (pos_term h b) hd
    interval_cases b <;> simp [h.1,h.2.1,h.2.2.1] at bound <;> omega
  refine ⟨b-3,by change b = b-3+3; omega,?_,?_⟩
  · intro k hk dv
    have d := birth_le h hp dv
    change b ≤ k at d
    omega
  · simpa only [show b-3+3=b by omega] using hd

/-- Any prime-order inversion forces both members of some consecutive
prime pair to be first introduced by composite selectors. Moreover the
smaller prime disappears immediately and no semiprime carrying it has
appeared before the larger prime's first occurrence as a factor. -/
theorem exceptional_pair_of_disorder (h : IsSeq a)
    (disorder : ¬ ∀ i j, (a i).Prime → (a j).Prime → a i < a j → i < j) :
    ∃ p q n m i j, p.Prime ∧ q.Prime ∧ 5 ≤ p ∧ p < q ∧
      (∀ r, r.Prime → p < r → r < q → False) ∧
      a i = p ∧ a j = q ∧ j < i ∧
      (∀ k ≤ n+2, ¬p ∣ a k) ∧ p ∣ a (n+3) ∧ ¬p ∣ a (n+4) ∧
      (∀ k ≤ m+2, ¬q ∣ a k) ∧ q ∣ a (m+3) ∧
      ¬(sel a h n).Prime ∧ ¬(sel a h m).Prime ∧
      (∀ k ≤ m+2, ∀ s, s.Prime → a k ≠ s*p) := by
  classical
  by_contra no
  apply disorder
  apply prime_order_of_consecutive h
  intro p q i j hp hq pq gap ei ej
  by_contra! bad
  have ji : j < i := by
    have impossible : i ≠ j := by rintro rfl; omega
    omega
  have p5 : 5 ≤ p := by
    by_contra! sm
    have less := OMA.R_oeis_a357992_R2.small_order h (ei ▸ hp) (show a i < a j by omega) (by omega)
    omega
  have q5 : 5 ≤ q := by omega
  have short := consecutive_prime_bound hp hq pq gap
  obtain ⟨n,bp,pfresh,pdiv⟩ := record_position h hp p5
  obtain ⟨m,bq,qfresh,qdiv⟩ := record_position h hq q5
  have miss : ¬p ∣ a (n+4) := by
    intro adj
    have yy := (joint_second_form h hp pfresh pdiv adj).1
    rcases joint_lag_four h hp pfresh pdiv adj with step | ⟨step,_⟩
    · have := seq_injective h (step.trans ei.symm)
      have := before_larger_of_window h hp hq pq q5 ei ej (Or.inl (by omega))
      omega
    · have := seq_injective h (step.trans ei.symm)
      have noQ := no_larger_in_second_carrier h hp hq pq bp yy
      have win : i ≤ birth h p hp + 4 ∧ ¬ q ∣ a (birth h p hp + 1) := ⟨by omega,by simpa [bp] using noQ⟩
      have := before_larger_of_window h hp hq pq q5 ei ej (Or.inr win)
      omega
  have ps : ¬(sel a h n).Prime := by
    intro pp
    have step := prime_selector_birth h hp pfresh pdiv pp miss
    have := seq_injective h (step.trans ei.symm)
    have := before_larger_of_window h hp hq pq q5 ei ej (Or.inl (by omega))
    omega
  have qs : ¬(sel a h m).Prime := by
    intro pr
    have := before_prime_selected_successor h hp hq pq short q5 ei ej bq pr
    omega
  refine no ⟨p,q,n,m,i,j,hp,hq,p5,pq,gap,ei,ej,ji,pfresh,pdiv,miss,qfresh,qdiv,ps,qs,?_⟩
  intro k hk s hs eq
  have := before_of_earlier_semiprime h hp hq hs pq short q5 ei ej (by omega) eq
  omega
end Lag357992
#print axioms Lag357992.exceptional_pair_of_disorder
