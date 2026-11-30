import PrimorialBound
import BirthForm
namespace PrimeGap378233
open OMA.S_oeis_a378233

theorem large_prime_birth {q k : ℕ} (hq : q.Prime) (big : 17179869184 ≤ q)
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j) (hit : q ∣ a (k+3)) :
    a (k+3) = pick k*q := by
  rcases birth_form hq fresh hit with ⟨direct,_⟩|⟨_,form⟩
  · have bs {i : ℕ} (pos : 0 < i) (b : i ≤ k+2) :=
      (before_birth hq pos (fun j hj lt => fresh j hj (by omega))).1
    have bound := Nat.mul_le_mul (bs (i:=k+1) (by omega) (by omega)) (bs (i:=k+2) (by omega) (by omega))
    have cap : a (k+1)*a (k+2) ≤ q^4 := by convert bound using 1; ring
    obtain ⟨p,lt,hp,miss⟩ := missing_prime_below_of_le_fourth big (Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega))) cap
    exact False.elim (miss (direct_birth_forces_primorial hq fresh direct p hp lt))
  · exact form

theorem multiples_in_every_tail {m : ℕ} (hm : 0 < m) (N : ℕ) :
    ∃ j, N < j ∧ m ∣ a j := by
  let cap := (Finset.range (N+1)).sup a
  let w := m*(cap+1)
  have wp : 0 < w := Nat.mul_pos hm (by omega)
  obtain ⟨q,large,prime⟩ := Nat.exists_infinite_primes (max (w+1) 17179869184)
  have big : 17179869184 ≤ q := le_trans (le_max_right ..) large
  have wq : w < q := lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_left ..) large)
  obtain ⟨i,pos,_,div⟩ := factor_by_square prime
  have ex : ∃ i, 0 < i ∧ q ∣ a i := ⟨i,pos,div⟩
  let i := Nat.find ex
  obtain ⟨ip,hit⟩ := Nat.find_spec ex
  change 0 < i at ip
  change q ∣ a i at hit
  have i3 : 3 ≤ i := by
    by_contra! sm
    have low := Nat.le_of_dvd (all_pos _ ip) hit
    interval_cases i <;> simp_all <;> omega
  obtain ⟨k,ek⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
  have fresh (j) (jp : 0 < j) (b : j ≤ k+2) (d : q ∣ a j) : False :=
    Nat.find_min ex (show j < i by omega) ⟨jp,d⟩
  have form := large_prime_birth prime big fresh (ek ▸ hit)
  obtain ⟨pp,spec⟩ := output_spec k
  have mem : pick k*w ∈ terms k := by
    by_contra no
    have lb := spec.2 (show pick k*w ∈ _ from ⟨Nat.mul_pos pp.pos wp,no,dvd_mul_right ..⟩)
    rw [form] at lb
    exact (not_le_of_gt wq) (Nat.le_of_mul_le_mul_left lb pp.pos)
  obtain ⟨j,jp,_,ej⟩ := history_index mem
  have mc : cap < pick k*w := by
    have wc : cap+1 ≤ w := Nat.le_mul_of_pos_left _ hm
    exact lt_of_lt_of_le (by omega : cap < w) (Nat.le_mul_of_pos_left _ pp.pos)
  have past : N < j := by
    by_contra! small
    have le : a j ≤ cap := Finset.le_sup (f:=a) (Finset.mem_range.mpr (by omega : j < N+1))
    omega
  exact ⟨j,past,ej ▸ dvd_mul_of_dvd_right (dvd_mul_right m _) _⟩

end PrimeGap378233
#print axioms PrimeGap378233.multiples_in_every_tail
