import OMAStatements.S_oeis_a357992

/-! A357992 is David James Sycamore's sequence, formalized by Sudharsan
Rajendiran. The earlier reduction #154717 also uses the distinction between
the fresh-prime case and radical fallback. -/
namespace Lag357992
open OMA.S_oeis_a357992
open scoped Classical

variable {a : ℕ → ℕ}

theorem pos_term (h : IsSeq a) (i : ℕ) : 0 < a i := by
  by_cases hi : 3 ≤ i
  · obtain ⟨k,rfl⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
    exact (h.2.2.2 k).1.1
  · interval_cases i <;> simp [h.1,h.2.1,h.2.2.1]

theorem earlier_ne (h : IsSeq a) {i j : ℕ} (lt : i < j) : a i ≠ a j := by
  by_cases hj : 3 ≤ j
  · obtain ⟨k,rfl⟩ : ∃ k, j=k+3 := ⟨j-3,by omega⟩
    exact (h.2.2.2 k).1.2.1 i (by omega)
  · interval_cases j <;> interval_cases i <;> simp_all [h.1,h.2.1,h.2.2.1]

theorem seq_injective (h : IsSeq a) : Function.Injective a := by
  intro i j e
  rcases lt_trichotomy i j with lt|eq|lt
  · exact False.elim (earlier_ne h lt e)
  · exact eq
  · exact False.elim (earlier_ne h lt e.symm)

theorem one_lt_term (h : IsSeq a) {i : ℕ} (hi : 0 < i) : 1 < a i := by
  have p := pos_term h i
  have ne := earlier_ne h hi
  rw [h.1] at ne
  omega

theorem eventually_above (h : IsSeq a) (B : ℕ) : ∃ N : ℕ, ∀ i ≥ N, B < a i := by
  have avoids (m : ℕ) : ∃ N : ℕ, ∀ i ≥ N, a i ≠ m := by
    by_cases hit : ∃ j, a j = m
    · obtain ⟨j,rfl⟩ := hit
      exact ⟨j+1,fun i hi eq => by have := seq_injective h eq; omega⟩
    · exact ⟨0,fun i _ eq => hit ⟨i,eq⟩⟩
  induction B with
  | zero => exact ⟨0,fun i _ => pos_term h i⟩
  | succ b ih =>
    obtain ⟨N,prev⟩ := ih
    obtain ⟨M,skip⟩ := avoids (b+1)
    exact ⟨max M N,fun i hi => by have := prev i (by omega); have := skip i (by omega); omega⟩

def EligibleSelector (x y r : ℕ) : Prop :=
  r ∈ newPrimes x y ∨ (newPrimes x y = ∅ ∧ r = rad x)

theorem selector_exists (h : IsSeq a) (n : ℕ) :
    ∃ r, 1 < r ∧ Squarefree r ∧ r ∣ a (n+1) ∧ r ∣ a (n+3) ∧
      EligibleSelector (a (n+1)) (a (n+2)) r := by
  have hi := (h.2.2.2 n).1.2.2
  rcases hi with ⟨r,mem,dv⟩|⟨empty,dv⟩
  · have hm := Finset.mem_filter.mp mem
    have pp := Nat.prime_of_mem_primeFactors hm.1
    exact ⟨r,pp.one_lt,pp.squarefree,Nat.dvd_of_mem_primeFactors hm.1,dv,Or.inl mem⟩
  · have hx : 1 < a (n+1) := one_lt_term h (by omega)
    refine ⟨rad (a (n+1)),?_,?_,Nat.prod_primeFactors_dvd _,dv,Or.inr ⟨empty,rfl⟩⟩
    · simpa [rad,← Nat.radical_eq_prod_primeFactors] using Nat.one_lt_radical_iff.mpr hx
    · simpa [rad,← Nat.radical_eq_prod_primeFactors] using
        (UniqueFactorizationMonoid.squarefree_radical (a := a (n+1)))

noncomputable def sel (a : ℕ → ℕ) (h : IsSeq a) (n : ℕ) : ℕ := (selector_exists h n).choose

theorem sel_spec (h : IsSeq a) (n : ℕ) :
    1 < sel a h n ∧ Squarefree (sel a h n) ∧ sel a h n ∣ a (n+1) ∧ sel a h n ∣ a (n+3) ∧
      EligibleSelector (a (n+1)) (a (n+2)) (sel a h n) := (selector_exists h n).choose_spec

theorem smaller_seen (h : IsSeq a) {n r v : ℕ}
    (choose : EligibleSelector (a (n+1)) (a (n+2)) r)
    (pos : 0 < v) (hd : r ∣ v) (lt : v < a (n+3)) : ∃ k ≤ n+2, a k = v := by
  by_contra! none
  apply (not_le_of_gt lt) ((h.2.2.2 n).2 ?_)
  refine ⟨pos,none,?_⟩
  rcases choose with mem|⟨empty,rfl⟩
  · exact Or.inl ⟨r,mem,hd⟩
  · exact Or.inr ⟨empty,hd⟩

theorem unbounded_prime_factor (h : IsSeq a) (B : ℕ) :
    ∃ p, B < p ∧ p.Prime ∧ ∃ i, p ∣ a i := by
  by_contra! allsmall
  obtain ⟨q,hq,pq⟩ := Nat.exists_infinite_primes (B+1)
  obtain ⟨N,hN⟩ := eventually_above h (primorial B*q)
  obtain ⟨hr,sq,_,dv,leg⟩ := sel_spec h N
  have rb : sel a h N ≤ primorial B := by
    apply Nat.le_of_dvd (primorial_pos _)
    rw [← Nat.prod_primeFactors_of_squarefree sq]
    apply Finset.prod_primes_dvd
    · intro p hp; exact (Nat.prime_of_mem_primeFactors hp).prime
    · intro p hp
      have pr := Nat.prime_of_mem_primeFactors hp
      have bd : p ≤ B := by
        by_contra! bad
        exact allsmall p bad pr (N+3) ((Nat.dvd_of_mem_primeFactors hp).trans dv)
      exact Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),pr⟩)
  have lt := lt_of_le_of_lt (Nat.mul_le_mul_right q rb) (hN (N+3) (by omega))
  obtain ⟨j,_,eq⟩ := smaller_seen h leg (Nat.mul_pos (by omega) pq.pos) (dvd_mul_right ..) lt
  exact allsmall q (by omega) pq j (eq ▸ dvd_mul_left q _)

theorem first_factor_form (h : IsSeq a) {n q : ℕ} (hq : q.Prime)
    (fresh : ∀ j ≤ n+2, ¬ q ∣ a j) (div : q ∣ a (n+3)) :
    a (n+3) = sel a h n * q := by
  obtain ⟨hr,_,source,output,leg⟩ := sel_spec h n
  have qr : ¬ q ∣ sel a h n := fun d => fresh (n+1) (by omega) (d.trans source)
  obtain ⟨u,eu⟩ := output
  have qu : q ∣ u := (hq.dvd_mul.mp (eu ▸ div)).resolve_left qr
  have hu : 0 < u := by
    by_contra! z
    have hp := pos_term h (n+3)
    simp [eu,Nat.eq_zero_of_le_zero z] at hp
  have bd := Nat.le_of_dvd hu qu
  by_contra ne
  have gt : q < u := by by_contra! le; exact ne (by rw [eu, show q = u by omega])
  have lt : sel a h n * q < a (n+3) := eu ▸ Nat.mul_lt_mul_of_pos_left gt (by omega)
  obtain ⟨j,hj,ej⟩ := smaller_seen h leg (Nat.mul_pos (by omega) hq.pos) (dvd_mul_right ..) lt
  exact fresh j hj (ej ▸ dvd_mul_left q _)

theorem unbounded_multiples (h : IsSeq a) {m : ℕ} (hm : 0 < m) (B : ℕ) :
    ∃ j, B < j ∧ m ∣ a j := by
  let cap := (Finset.range (B+1)).sup a
  let w := m * (cap+1)
  have hw : 0 < w := Nat.mul_pos hm (by omega)
  obtain ⟨q,big,hq,has⟩ := unbounded_prime_factor h (max 3 w)
  let i := Nat.find has
  have div : q ∣ a i := Nat.find_spec has
  have fresh : ∀ j < i, ¬ q ∣ a j := fun j hj => Nat.find_min has hj
  have hi : 3 ≤ i := by
    by_contra! small
    have bound := Nat.le_of_dvd (pos_term h i) div
    have le : a i ≤ 3 := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with eq|eq|eq <;>
        simp [eq,h.1,h.2.1,h.2.2.1]
    omega
  obtain ⟨n,en⟩ : ∃ n, i = n+3 := ⟨i-3,by omega⟩
  have fq : ∀ j ≤ n+2, ¬ q ∣ a j := fun j hj => fresh j (by omega)
  have e := first_factor_form h hq fq (en ▸ div)
  obtain ⟨hr,_,_,_,leg⟩ := sel_spec h n
  have lt : sel a h n*w < a (n+3) := e ▸ Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  obtain ⟨j,_,ej⟩ := smaller_seen h leg (Nat.mul_pos (by omega) hw) (dvd_mul_right ..) lt
  have vbig : cap < sel a h n*w := by
    have hc : cap+1 ≤ w := Nat.le_mul_of_pos_left _ hm
    have hv : w ≤ sel a h n*w := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have jb : B < j := by
    by_contra! small
    have le : a j ≤ cap := Finset.le_sup (f:=a) (Finset.mem_range.mpr (show j < B+1 by omega))
    rw [ej] at le
    omega
  exact ⟨j,jb,ej ▸ dvd_mul_of_dvd_right (dvd_mul_right m _) _⟩

end Lag357992
#print axioms Lag357992.unbounded_multiples
