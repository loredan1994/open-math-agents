import FactorBirth
namespace PrimeGap378233
open OMA.S_oeis_a378233

theorem before_value {p k : ℕ} (hp : p.Prime)
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬p ∣ a j) : a (k+3) ≤ pick k*p := by
  apply (output_spec k).2.2
  refine ⟨Nat.mul_pos (output_spec k).1.pos hp.pos,?_,dvd_mul_right ..⟩
  intro mem
  obtain ⟨j,hj,b,eq⟩ := history_index mem
  exact fresh j hj b (eq ▸ dvd_mul_left p _)

theorem birth_form {q k : ℕ} (hq : q.Prime)
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j) (hit : q ∣ a (k+3)) :
    (pick k=q ∧ a (k+3)=q) ∨ (pick k ≠ q ∧ a (k+3)=pick k*q) := by
  obtain ⟨prime,spec⟩ := output_spec k
  by_cases eq : pick k=q
  · left
    refine ⟨eq,le_antisymm (spec.2 ⟨hq.pos,?_,eq ▸ dvd_refl q⟩) (Nat.le_of_dvd (all_pos _ (by omega)) hit)⟩
    intro mem
    obtain ⟨j,h,b,ej⟩ := history_index mem
    exact fresh j h b (ej ▸ dvd_refl q)
  · right
    refine ⟨eq,le_antisymm (before_value hq fresh) ?_⟩
    obtain ⟨m,em⟩ := spec.1.2.2
    rw [em] at hit ⊢
    have mp : 0 < m := Nat.pos_of_mul_pos_left (lt_of_lt_of_eq (all_pos _ (by omega)) em)
    have qm := (hq.dvd_mul.mp hit).resolve_left (fun d => eq ((Nat.prime_dvd_prime_iff_eq hq prime).mp d).symm)
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd mp qm)

theorem direct_birth_forces_primorial {q k : ℕ} (hq : q.Prime)
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j) (direct : pick k=q) :
    ∀ p, p.Prime → p < q → p ∣ a (k+1)*a (k+2) := by
  let x := a (k+1)*a (k+2)
  have xp : 0 < x := Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega))
  have mx : gpf x ≤ q := by
    apply Finset.sup_le
    intro d hd
    have prime := Nat.prime_of_mem_primeFactors hd
    rcases prime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hd) with e|e
    · exact (before_birth hq (by omega : 0 < k+1) (fun j pos b => fresh j pos (by omega))).2 d prime e
    · exact (before_birth hq (by omega : 0 < k+2) (fun j pos b => fresh j pos (by omega))).2 d prime e
  change thePrime x=q at direct
  by_cases kernel : PrimorialKernel x
  · intro p prime lt
    by_contra no
    have le := (kernel_isLeast xp kernel).2 (show p ∈ _ from ⟨prime,no⟩)
    omega
  · have lt := (gap_isGreatest xp kernel).1.2.1
    omega

theorem missing_predecessor_released {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (neighbors : ∀ s, s.Prime → s < q → s ≤ p)
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j) (hit : q ∣ a (k+3))
    (missing : ∀ j, 0 < j → j ≤ k+3 → a j ≠ p) (previous : ¬p ∣ a (k+2)) : a (k+4)=p := by
  have no : ¬p ∣ a (k+3) := by
    rcases birth_form hq fresh hit with ⟨_,eq⟩|⟨_,eq⟩
    · rw [eq]; exact fun d => (ne_of_lt lt) ((Nat.prime_dvd_prime_iff_eq hp hq).mp d)
    · rw [eq]; intro factor
      have pp : p ∣ pick k := (hp.dvd_mul.mp factor).resolve_right
        (fun d => lt.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp d))
      have ds := output_spec k
      have pm : p ∉ terms k := by
        intro mem
        obtain ⟨j,pos,b,ej⟩ := history_index mem
        exact missing j pos (by omega) ej
      have pe : p=pick k := (Nat.prime_dvd_prime_iff_eq hp ds.1).mp pp
      have small : a (k+3) ≤ p := ds.2.2 ⟨hp.pos,pm,pe ▸ dvd_refl _⟩
      exact (not_lt_of_ge small) (lt.trans_le (Nat.le_of_dvd (all_pos _ (by omega)) hit))
  let x := a (k+2)*a (k+3)
  have xp : 0 < x := Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega))
  have top : gpf x ≤ q := by
    apply Finset.sup_le
    intro s hs
    have sp := Nat.prime_of_mem_primeFactors hs
    rcases sp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hs) with d|d
    · exact (before_birth hq (by omega : 0 < k+2) (fun j pos b => fresh j pos (by omega))).2 s sp d
    · exact (before_birth hq (by omega : 0 < k+3) (fun j pos b => fresh j pos (by omega))).2 s sp d
  have pickp : pick (k+1)=p := selects_predecessor xp hp hq lt (dvd_mul_of_dvd_right hit _) (fun d =>
    (hp.dvd_mul.mp d).elim previous no) top neighbors
  have spec := (output_spec (k+1)).2
  rw [pickp] at spec
  apply le_antisymm (spec.2 ⟨hp.pos,?_,dvd_refl _⟩) (Nat.le_of_dvd (all_pos _ (by omega)) spec.1.2.2)
  intro mem
  obtain ⟨j,pos,b,ej⟩ := history_index mem
  exact missing j pos b ej

end PrimeGap378233
#print axioms PrimeGap378233.missing_predecessor_released
