import BirthForm
import SharpPrimorial
namespace PrimeGap378233
open OMA.S_oeis_a378233

/-- From prime 19 onwards a first factor always appears as a semiprime. -/
theorem semiprime_birth_from_nineteen {q k : ℕ} (hq : q.Prime) (large : 19 ≤ q)
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j) (hit : q ∣ a (k+3)) :
    a (k+3) = pick k*q := by
  rcases birth_form hq fresh hit with ⟨direct,_⟩|⟨_,eq⟩
  · have b {i : ℕ} (h : 0 < i) (hi : i ≤ k+2) := (before_birth hq h (fun j jp lt => fresh j jp (by omega))).1
    have lim := Nat.mul_le_mul (b (i:=k+1) (by omega) (by omega)) (b (i:=k+2) (by omega) (by omega))
    have cap : a (k+1)*a (k+2) ≤ q^4 := by convert lim using 1; ring
    obtain ⟨p,lt,hp,miss⟩ := missing_prime_below_fourth_from_nineteen hq large
      (Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega))) cap
    exact False.elim (miss (direct_birth_forces_primorial hq fresh direct p hp lt))
  · exact eq

theorem following_bound {q k : ℕ} (hq : q.Prime) (large : 19 ≤ q)
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j) (hit : q ∣ a (k+3)) :
    pick (k+1) < q ∧ a (k+4) ≤ pick (k+1)*q := by
  let x := a (k+2)*a (k+3)
  have xp : 0 < x := Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega))
  have b {i : ℕ} (pos : 0 < i) (hi : i ≤ k+3) := before_birth hq pos (fun j jp lt => fresh j jp (by omega))
  have lim := Nat.mul_le_mul (b (i:=k+2) (by omega) (by omega)).1 (b (i:=k+3) (by omega) (by omega)).1
  have xcap : x ≤ q^4 := by dsimp [x]; convert lim using 1; ring
  obtain ⟨p,lt,hp,absent⟩ := missing_prime_below_fourth_from_nineteen hq large xp xcap
  have qx : q ∣ x := dvd_mul_of_dvd_right hit _
  have gap : ¬PrimorialKernel x := fun h => absent (h p q hp hq lt.le qx)
  have g : gpf x ≤ q := by
    apply Finset.sup_le
    intro s hs
    have sp := Nat.prime_of_mem_primeFactors hs
    rcases sp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hs) with d|d
    · exact (b (by omega : 0 < k+2) (by omega)).2 _ sp d
    · exact (b (by omega : 0 < k+3) (by omega)).2 _ sp d
  refine ⟨(gap_isGreatest xp gap).1.2.1.trans_le g,?_⟩
  obtain ⟨pp,spec⟩ := output_spec (k+1)
  apply spec.2
  refine ⟨Nat.mul_pos pp.pos hq.pos,?_,dvd_mul_right ..⟩
  intro mem
  obtain ⟨j,jp,up,ej⟩ := history_index mem
  by_cases early : j ≤ k+2
  · exact fresh j jp early (ej ▸ dvd_mul_left q _)
  have index : j=k+3 := by omega
  have d : pick (k+1) ∣ a (k+3) := index ▸ ej ▸ dvd_mul_right _ _
  exact (thePrime_spec xp).2 (dvd_mul_of_dvd_right d _)

/-- The step after a prime first divides a term cannot introduce any larger
prime factor, and an absent predecessor gets another chance at the following step. -/
theorem second_chance {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (large : 19 ≤ q) (neighbors : ∀ s, s.Prime → s < q → s ≤ p)
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j) (hit : q ∣ a (k+3))
    (missing : ∀ j, 0 < j → j ≤ k+4 → a j ≠ p)
    (free : ¬p ∣ a (k+4)) : a (k+5) = p := by
  obtain ⟨lt,cap⟩ := following_bound hq large fresh hit
  have S := output_spec (k+1)
  obtain ⟨m,em⟩ := S.2.1.2.2
  have bound : m ≤ q := Nat.le_of_mul_le_mul_left (em ▸ cap) S.1.pos
  have mp : 0 < m := Nat.pos_of_mul_pos_left (lt_of_lt_of_eq (all_pos _ (by omega)) em)
  have first := semiprime_birth_from_nineteen hq large fresh hit
  have nz : ¬p ∣ a (k+3) := by
    rw [first]
    intro d
    have dsel := (hp.dvd_mul.mp d).resolve_right (fun v => pq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp v))
    have S0 := output_spec k
    have sel := ((Nat.prime_dvd_prime_iff_eq hp S0.1).mp dsel).symm
    have absent : p ∉ terms k := by
      intro mem
      obtain ⟨j,jp,jb,ej⟩ := history_index mem
      exact missing j jp (by omega) ej
    have small := S0.2.2 (show p ∈ _ from ⟨hp.pos,absent,sel ▸ dvd_refl _⟩)
    exact (not_lt_of_ge small) (pq.trans_le (Nat.le_of_dvd (all_pos _ (by omega)) hit))
  let x := a (k+3)*a (k+4)
  have xp : 0 < x := Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega))
  have top : gpf x ≤ q := by
    apply Finset.sup_le
    intro s hs
    have sp := Nat.prime_of_mem_primeFactors hs
    rcases sp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hs) with d|d
    · exact (before_birth hq (by omega : 0 < k+3) (fun j jp b => fresh j jp (by omega))).2 s sp d
    · rw [em] at d
      rcases sp.dvd_mul.mp d with d|d
      · exact (Nat.le_of_dvd S.1.pos d).trans lt.le
      · exact (Nat.le_of_dvd mp d).trans bound
  have pickp : pick (k+2)=p := selects_predecessor xp hp hq pq (dvd_mul_of_dvd_left hit _) (fun d =>
    (hp.dvd_mul.mp d).elim nz free) top neighbors
  have spec := (output_spec (k+2)).2
  rw [pickp] at spec
  apply le_antisymm (spec.2 ⟨hp.pos,?_,dvd_refl _⟩) (Nat.le_of_dvd (all_pos _ (by omega)) spec.1.2.2)
  intro mem
  obtain ⟨j,jp,up,ej⟩ := history_index mem
  exact missing j jp up ej

end PrimeGap378233
#print axioms PrimeGap378233.second_chance
