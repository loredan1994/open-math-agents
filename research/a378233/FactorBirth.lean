import KernelOrder
namespace PrimeGap378233
open OMA.S_oeis_a378233

theorem before_birth {p i : ℕ} (hp : p.Prime) (hi : 0 < i)
    (fresh : ∀ j, 0 < j → j < i → ¬ p ∣ a j) :
    a i ≤ p*p ∧ ∀ q, q.Prime → q ∣ a i → q ≤ p := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have p2 := hp.two_le
    by_cases small : i ≤ 2
    · have sm : a i ≤ 2 := by interval_cases i <;> simp_all
      exact ⟨by nlinarith, fun q _ d => (Nat.le_of_dvd (all_pos i hi) d).trans (by omega)⟩
    obtain ⟨k,rfl⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
    let x := a (k+1)*a (k+2)
    have xp : 0 < x := Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega))
    have px : ¬p ∣ x := by
      intro d
      rcases hp.dvd_mul.mp d with d|d
      · exact fresh _ (by omega) (by omega) d
      · exact fresh _ (by omega) (by omega) d
    have dcap : pick k ≤ p := by
      change thePrime x ≤ p
      by_cases kernel : PrimorialKernel x
      · exact (kernel_isLeast xp kernel).2 ⟨hp,px⟩
      have mx : gpf x ≤ p := by
        apply Finset.sup_le
        intro q hq
        have prop := Nat.prime_of_mem_primeFactors hq
        rcases prop.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with e|e
        · exact (ih (k+1) (by omega) (by omega) (fun j pos b => fresh j pos (by omega))).2 q prop e
        · exact (ih (k+2) (by omega) (by omega) (fun j pos b => fresh j pos (by omega))).2 q prop e
      exact (gap_isGreatest xp kernel).1.2.1.le.trans mx
    obtain ⟨prime,spec⟩ := output_spec k
    have free : pick k*p ∉ terms k := by
      intro mem
      obtain ⟨j,pos,lt,ej⟩ := history_index mem
      exact fresh j pos (by omega) (ej ▸ dvd_mul_left p _)
    have cap := spec.2 (show pick k*p ∈ _ from ⟨Nat.mul_pos prime.pos hp.pos,free,dvd_mul_right ..⟩)
    refine ⟨cap.trans (Nat.mul_le_mul_right _ dcap),?_⟩
    obtain ⟨m,em⟩ := spec.1.2.2
    have mt : m ≤ p := Nat.le_of_mul_le_mul_left (em ▸ cap) prime.pos
    have mp : 0 < m := Nat.pos_of_mul_pos_left (lt_of_lt_of_eq (all_pos _ (by omega)) em)
    intro q hq factor
    rw [em] at factor
    rcases hq.dvd_mul.mp factor with l|r
    · exact (Nat.le_of_dvd prime.pos l).trans dcap
    · exact (Nat.le_of_dvd mp r).trans mt

theorem smaller_factor_before {p q i : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lt : p < q) (hi : 0 < i) (factor : q ∣ a i) :
    ∃ j, 0 < j ∧ j < i ∧ p ∣ a j := by
  by_contra! h
  exact (not_le_of_gt lt) ((before_birth hp hi h).2 q hq factor)

theorem factor_by_square {p : ℕ} (hp : p.Prime) :
    ∃ j, 0 < j ∧ j ≤ p*p ∧ p ∣ a j := by
  by_contra! fresh
  let B := p*p
  let f := fun n : ℕ => a (n+1)
  have inj : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i j with lt|equal|gt
    · exact False.elim (earlier_ne (m:=i+1) (n:=j+1) (by omega) (by omega) eq)
    · exact equal
    · exact False.elim (earlier_ne (m:=j+1) (n:=i+1) (by omega) (by omega) eq.symm)
  have sub : (Finset.range (B+1)).image f ⊆ Finset.Icc 1 B := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hz
    have b := Finset.mem_range.mp hn
    exact Finset.mem_Icc.mpr ⟨all_pos (n+1) (by omega),
      (before_birth hp (by omega : 0 < n+1) (fun j pos lt => fresh j pos (by dsimp [B] at b; omega))).1⟩
  have count := Finset.card_le_card sub
  simp [Finset.card_image_of_injective _ inj,Nat.card_Icc] at count

end PrimeGap378233
#print axioms PrimeGap378233.factor_by_square
#print axioms PrimeGap378233.smaller_factor_before
