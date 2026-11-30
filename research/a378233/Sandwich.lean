import TwoChances
namespace PrimeGap378233
open OMA.S_oeis_a378233

theorem inversion_requires_sandwich {p q t : ℕ} (hp : p.Prime) (hq : q.Prime) (large : 19 ≤ q)
    (pq : p < q) (neighbors : ∀ s, s.Prime → s < q → s ≤ p)
    (tp : 0 < t) (qt : a t=q) (missing : ∀ j, 0 < j → j ≤ t → a j ≠ p) :
    ∃ k, k+5 ≤ t ∧ (∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j) ∧
      a (k+3)=pick k*q ∧ p ∣ a (k+2) ∧ p ∣ a (k+4) := by
  have qtdiv : q ∣ a t := qt ▸ dvd_refl q
  have ex : ∃ i, 0 < i ∧ q ∣ a i := ⟨t,tp,qtdiv⟩
  let i := Nat.find ex
  obtain ⟨ip,hit⟩ := Nat.find_spec ex
  change 0 < i at ip
  change q ∣ a i at hit
  have it : i ≤ t := Nat.find_min' ex ⟨tp,qtdiv⟩
  have i3 : 3 ≤ i := by
    by_contra! sm
    have low := Nat.le_of_dvd (all_pos _ ip) hit
    interval_cases i <;> simp_all <;> omega
  obtain ⟨k,ek⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
  have fresh (j) (pos : 0 < j) (b : j ≤ k+2) (d : q ∣ a j) : False :=
    Nat.find_min ex (show j < i by omega) ⟨pos,d⟩
  have born : q ∣ a (k+3) := ek ▸ hit
  have form := semiprime_birth_from_nineteen hq large fresh born
  have diff : a (k+3) ≠ q := by
    have more := Nat.mul_lt_mul_of_pos_right (output_spec k).1.one_lt hq.pos
    rw [one_mul,← form] at more
    exact more.ne'
  have later : a (k+4) ≠ q := by
    intro eq
    have S := output_spec (k+1)
    have eqsel := (Nat.prime_dvd_prime_iff_eq S.1 hq).mp (eq ▸ S.2.1.2.2)
    have nex := (thePrime_spec (Nat.mul_pos (all_pos (k+2) (by omega)) (all_pos (k+3) (by omega)))).2
    change ¬pick (k+1) ∣ a (k+2)*a (k+3) at nex
    exact nex (eqsel ▸ dvd_mul_of_dvd_right born _)
  have time : k+5 ≤ t := by
    by_contra! sm
    rcases (show t=k+3 ∨ t=k+4 by omega) with e|e
    · exact diff (e ▸ qt)
    · exact later (e ▸ qt)
  refine ⟨k,time,fresh,form,?_,?_⟩
  · by_contra miss
    have eq := missing_predecessor_released hp hq pq neighbors fresh born
      (fun j pos b => missing j pos (by omega)) miss
    exact missing _ (by omega) (by omega) eq
  · by_contra miss
    have eq := second_chance hp hq pq large neighbors fresh born
      (fun j pos b => missing j pos (by omega)) miss
    exact missing _ (by omega) time eq

end PrimeGap378233
#print axioms PrimeGap378233.inversion_requires_sandwich
