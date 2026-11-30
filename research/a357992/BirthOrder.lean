import LagSelectors
namespace Lag357992
open OMA.S_oeis_a357992
open scoped Classical

noncomputable def birth {a : ℕ → ℕ} (h : IsSeq a) (p : ℕ) (hp : p.Prime) : ℕ :=
  Nat.find (show ∃ j, p ∣ a j from by
    obtain ⟨j,_,hd⟩ := unbounded_multiples h hp.pos 0
    exact ⟨j,hd⟩)

theorem birth_div {a : ℕ → ℕ} (h : IsSeq a) (p : ℕ) (hp : p.Prime) :
    p ∣ a (birth h p hp) := by
  unfold birth
  exact Nat.find_spec (p := fun k : ℕ => p ∣ a k) _

theorem birth_le {a : ℕ → ℕ} (h : IsSeq a) {p i : ℕ} (hp : p.Prime)
    (hd : p ∣ a i) : birth h p hp ≤ i := Nat.find_min' _ hd

theorem birth_strict {a : ℕ → ℕ} (h : IsSeq a) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (pq : p < q) : birth h p hp < birth h q hq := by
  let j := birth h q hq
  have dj : q ∣ a j := birth_div h q hq
  have fresh : ∀ k < j, ¬ q ∣ a k := fun k hk hd => (Nat.not_le_of_lt hk) (birth_le h hq hd)
  by_cases small : j ≤ 2
  · have h2 := hp.two_le
    have bound := Nat.le_of_dvd (pos_term h j) dj
    have j2 : j = 2 := by
      by_contra ne
      rcases (show j = 0 ∨ j = 1 by omega) with he | he <;> simp [he,h.1,h.2.1] at bound <;> omega
    have q3 : q = 3 := by rw [j2,h.2.2.1] at bound; omega
    have p2 : p = 2 := by omega
    have pd : p ∣ a 1 := by rw [p2,h.2.1]
    have := birth_le h hp pd
    change birth h p hp < j
    omega
  obtain ⟨n,en⟩ : ∃ n, j = n+3 := ⟨j-3,by omega⟩
  have eq := first_factor_form h hq (n:=n) (fun k hk => fresh k (by omega)) (en ▸ dj)
  have s := sel_spec h n
  have lt : sel a h n*p < a (n+3) := eq ▸ Nat.mul_lt_mul_of_pos_left pq (by have := s.1; omega)
  obtain ⟨k,hk,ek⟩ := smaller_seen h s.2.2.2.2 (Nat.mul_pos (by have := s.1; omega) hp.pos)
    (dvd_mul_right ..) lt
  have bk := birth_le h hp (i:=k) (ek ▸ dvd_mul_left p _)
  change birth h p hp < j
  omega

theorem birth_lag_lower {a : ℕ → ℕ} (h : IsSeq a) {p i : ℕ}
    (hp : p.Prime) (p5 : 5 ≤ p) (e : a i = p) : birth h p hp + 2 ≤ i := by
  have i3 : 3 ≤ i := by
    by_contra! sm
    interval_cases i <;> simp [h.1,h.2.1,h.2.2.1] at e <;> omega
  obtain ⟨n,rfl⟩ : ∃ n, i=n+3 := ⟨i-3,by omega⟩
  have s := sel_spec h n
  have d := s.2.2.2.1
  rw [e] at d
  have eq := ((Nat.dvd_prime hp).mp d).resolve_left (by have := s.1; omega)
  have b := birth_le h hp (i:=n+1) (eq ▸ s.2.2.1)
  omega

/-- Knowing a prime has appeared as a term by the third position following
its first occurrence as a divisor suffices to order all prime terms. -/
theorem order_of_lag_three {a : ℕ → ℕ} (h : IsSeq a)
    (upper : ∀ p, ∀ hp : p.Prime, 5 ≤ p → ∃ k ≤ birth h p hp + 3, a k = p)
    {i j : ℕ} (pi : (a i).Prime) (pj : (a j).Prime) (lt : a i < a j) : i < j := by
  by_cases big : 5 ≤ a i
  · obtain ⟨k,hk,ek⟩ := upper (a i) pi big
    have ki := seq_injective h ek
    have lower := birth_lag_lower h pj (by omega) rfl
    have before := birth_strict h pi pj lt
    have ne : i ≠ j := by rintro rfl; omega
    omega
  · have lo := pi.two_le
    have ne4 : a i ≠ 4 := by rintro he; rw [he] at pi; exact (by decide : ¬Nat.Prime 4) pi
    have ne0 : j ≠ 0 := by rintro rfl; simp [h.1] at lt; omega
    rcases (show a i = 2 ∨ a i = 3 by omega) with he|he
    · have ei := seq_injective h (he.trans h.2.1.symm)
      have ne : j ≠ 1 := by rintro rfl; rw [h.2.1] at lt; omega
      omega
    · have ei := seq_injective h (he.trans h.2.2.1.symm)
      have ne1 : j ≠ 1 := by rintro rfl; rw [h.2.1] at lt; omega
      have ne2 : j ≠ 2 := by rintro rfl; rw [h.2.2.1] at lt; omega
      omega
end Lag357992
#print axioms Lag357992.birth_strict
#print axioms Lag357992.order_of_lag_three
