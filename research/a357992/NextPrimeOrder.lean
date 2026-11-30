import LatePair
namespace Lag357992
open OMA.S_oeis_a357992

/-- Any earlier semiprime carrying p forces p to be emitted before a
nearby larger prime q occurs as a term, for either type of q selector. -/
theorem before_of_earlier_semiprime {a : ℕ → ℕ} (h : IsSeq a)
    {p q s i j k : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (pq : p < q) (short : q < 2*p) (q5 : 5 ≤ q) (ei : a i = p) (ej : a j = q)
    (hk : k < birth h q hq) (ek : a k = s*p) : i < j := by
  have lower := birth_lag_lower h hq q5 ej
  have ne : i ≠ j := by rintro rfl; omega
  have large : 3 < s*p := by
    have ps : 2 ≤ s := hs.two_le
    have pp := hp.two_le
    nlinarith
  have kb : 3 ≤ k := by
    by_contra! sm
    interval_cases k <;> simp [h.1,h.2.1,h.2.2.1] at ek <;> omega
  obtain ⟨t,rfl⟩ : ∃ t, k=t+3 := ⟨k-3,by omega⟩
  by_cases early : i ≤ t+2
  · omega
  have miss : ∀ v ≤ t+2, a v ≠ p := by
    intro v hv eq
    have vi := seq_injective h (eq.trans ei.symm)
    omega
  rcases late_semiprime_lag h hp hs hq pq short ek miss (fun v hv d => (Nat.not_le_of_lt (by omega : v < birth h q hq)) (birth_le h hq d)) with e | e <;>
    have := seq_injective h (e.trans ei.symm) <;> omega

/-- A prime q introduced through a prime selector follows every prime
strictly between q/2 and q as a term of the sequence. -/
theorem before_prime_selected_successor {a : ℕ → ℕ} (h : IsSeq a)
    {p q i j n : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q) (short : q < 2*p)
    (q5 : 5 ≤ q) (ei : a i = p) (ej : a j = q)
    (bq : birth h q hq = n+3) (primeSel : (sel a h n).Prime) : i < j := by
  let s := sel a h n
  have fresh : ∀ k ≤ n+2, ¬q ∣ a k := by
    intro k hk d
    have := birth_le h hq d
    omega
  have dq := birth_div h q hq
  rw [bq] at dq
  have x := first_factor_form h hq fresh dq
  change a (n+3) = s*q at x
  have pos := primeSel.pos
  have bound : s*p < a (n+3) := x ▸ Nat.mul_lt_mul_of_pos_left pq pos
  obtain ⟨k,hk,ek⟩ := smaller_seen h (sel_spec h n).2.2.2.2
    (Nat.mul_pos pos hp.pos) (dvd_mul_right s p) bound
  change a k = s*p at ek
  exact before_of_earlier_semiprime h hp hq primeSel pq short q5 ei ej (by omega) ek
end Lag357992
#print axioms Lag357992.before_prime_selected_successor
#print axioms Lag357992.before_of_earlier_semiprime
