import OMAReductions.R_oeis_a357992_R2
-- David James Sycamore proposed A357992; Sudharsan Rajendiran registered its statement.
-- Michael De Vlieger computed terms. Survexman (#154717) observed how recurrent prime losses imply surjectivity.
-- This alternative reduction proves surjectivity outright and splits prime order at first appearances as divisors.
namespace Lag357992Child
open Lag357992
open OMA.S_oeis_a357992
variable {a : ℕ → ℕ}

def EligibleSelector (x y r : ℕ) : Prop :=
  r ∈ newPrimes x y ∨ (newPrimes x y = ∅ ∧ r = rad x)

noncomputable def sel (a : ℕ → ℕ) (h : IsSeq a) (n : ℕ) : ℕ :=
  (selector_exists h n).choose

theorem sel_spec (h : IsSeq a) (n : ℕ) :
    1 < sel a h n ∧ Squarefree (sel a h n) ∧ sel a h n ∣ a (n+1) ∧ sel a h n ∣ a (n+3) ∧
      EligibleSelector (a (n+1)) (a (n+2)) (sel a h n) := Lag357992.sel_spec h n

theorem first_factor_form (h : IsSeq a) {n q : ℕ} (hq : q.Prime)
    (fresh : ∀ j ≤ n+2, ¬ q ∣ a j) (div : q ∣ a (n+3)) :
    a (n+3) = sel a h n * q := Lag357992.first_factor_form h hq fresh div

theorem joint_second_form (h : IsSeq a) {p n : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬ p ∣ a j) (d1 : p ∣ a (n+3)) (d2 : p ∣ a (n+4)) :
    a (n+4) = sel a h (n+1)*p ∧ sel a h n ≠ sel a h (n+1) ∧
    ∃ t, t.Prime ∧ p < t ∧ t < 2*p ∧ ∀ i ≤ n+3, ¬t ∣ a i := Lag357992.joint_second_form h hp fresh d1 d2

/-- At the step immediately after a fresh-prime introduction, a radical
fallback can only select a divisor of the preceding selector. -/
theorem second_selector_prime_or_dvd (h : IsSeq a) {n p : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬ p ∣ a j) (div : p ∣ a (n+3)) :
    (sel a h (n+1)).Prime ∨ sel a h (n+1) ∣ sel a h n := by
  have born := first_factor_form h hp fresh div
  obtain ⟨_,_,_,_,leg⟩ := sel_spec h (n+1)
  rcases leg with mem|⟨empty,eq⟩
  · exact Or.inl (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp mem).1)
  · right
    rw [eq]
    apply Finset.prod_primes_dvd
    · intro q hq
      exact (Nat.prime_of_mem_primeFactors hq).prime
    · intro q hq
      have hq' := Nat.prime_of_mem_primeFactors hq
      have dvd : q ∣ a (n+3) := by
        by_contra miss
        have mem : q ∈ newPrimes (a (n+2)) (a (n+3)) :=
          Finset.mem_filter.mpr ⟨hq,miss⟩
        have e : newPrimes (a (n+2)) (a (n+3)) = ∅ := empty
        simp [e] at mem
      rw [born] at dvd
      rcases hq'.dvd_mul.mp dvd with qr|qp
      · exact qr
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq' hp).mp qp
        exact False.elim (fresh _ (by omega) (Nat.dvd_of_mem_primeFactors hq))

theorem second_selector_prime (h : IsSeq a) {n p : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬ p ∣ a j) (div : p ∣ a (n+3))
    (incoming : (sel a h n).Prime) : (sel a h (n+1)).Prime := by
  rcases second_selector_prime_or_dvd h hp fresh div with pr|dvd
  · exact pr
  · have hs := (sel_spec h (n+1)).1
    have eq := ((Nat.dvd_prime incoming).mp dvd).resolve_left (by omega)
    rwa [eq]

theorem birth_after_carried_selector (h : IsSeq a) {n p : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬ p ∣ a j) (div : p ∣ a (n+3))
    (carried : sel a h n ∣ a (n+4)) (miss : ¬ p ∣ a (n+4)) :
    a (n+5) = p := by
  rcases birth_two_or_competitor h hp fresh div miss with eq|⟨_,s,_,sr,sm,_,_⟩
  · exact eq
  · exact False.elim (sm (sr.trans carried))

/-- In two consecutive radical fallbacks around a fresh-prime introduction
the selector stays equal. Its prime factors are exactly the prime factors
of the intervening old term. -/
theorem double_fallback_selector_eq (h : IsSeq a) {n p : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬ p ∣ a j) (div : p ∣ a (n+3))
    (fallback₁ : newPrimes (a (n+1)) (a (n+2)) = ∅)
    (fallback₂ : newPrimes (a (n+2)) (a (n+3)) = ∅) :
    sel a h (n+1) = sel a h n := by
  have geteq {x y r} (empty : newPrimes x y = ∅) (eligible : EligibleSelector x y r) :
      r = rad x := by
    rcases eligible with m|⟨_,eq⟩
    · simp [empty] at m
    · exact eq
  have supports {x y q} (empty : newPrimes x y = ∅) (mem : q ∈ x.primeFactors) :
      q ∣ y := by
    by_contra miss
    have m : q ∈ newPrimes x y := Finset.mem_filter.mpr ⟨mem,miss⟩
    simp [empty] at m
  have rEq := geteq fallback₁ (sel_spec h n).2.2.2.2
  have sEq := geteq fallback₂ (sel_spec h (n+1)).2.2.2.2
  have born := first_factor_form h hp fresh div
  have prev := (sel_spec h n).2.2.1
  have same : (a (n+2)).primeFactors = (a (n+1)).primeFactors := by
    ext q
    constructor
    · intro m
      have pq := Nat.prime_of_mem_primeFactors m
      have dq := supports fallback₂ m
      rw [born] at dq
      rcases pq.dvd_mul.mp dq with dr|dp
      · exact pq.mem_primeFactors (dr.trans prev) (pos_term h _).ne'
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq pq hp).mp dp
        exact False.elim (fresh _ (by omega) (Nat.dvd_of_mem_primeFactors m))
    · intro m
      exact (Nat.prime_of_mem_primeFactors m).mem_primeFactors (supports fallback₁ m)
        (pos_term h _).ne'
  rw [sEq,rEq]
  simp only [rad,same]

end Lag357992Child

namespace Lag357992Child
open Lag357992
open OMA.S_oeis_a357992
variable {a : ℕ → ℕ}

theorem double_fallback_birth (h : IsSeq a) {n p : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬ p ∣ a j) (div : p ∣ a (n+3))
    (fallback₁ : newPrimes (a (n+1)) (a (n+2)) = ∅)
    (fallback₂ : newPrimes (a (n+2)) (a (n+3)) = ∅) : a (n+5) = p := by
  have eq := double_fallback_selector_eq h hp fresh div fallback₁ fallback₂
  have dv := (sel_spec h (n+1)).2.2.2.1
  rw [eq] at dv
  exact birth_after_carried_selector h hp fresh div dv
    (fun adj => (joint_second_form h hp fresh div adj).2.1 eq.symm)

/-- Two consecutive carriers of a freshly introduced prime force the next
selector to be a new prime absent from the first selector. -/
theorem joint_new_selector (h : IsSeq a) {n p : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬ p ∣ a j) (div : p ∣ a (n+3)) (adj : p ∣ a (n+4)) :
    (sel a h (n+1)).Prime ∧ ¬ sel a h (n+1) ∣ sel a h n := by
  have leg := (sel_spec h (n+1)).2.2.2.2
  have first := (sel_spec h n).2.2.2.2
  have ne := (joint_second_form h hp fresh div adj).2.1
  have born := first_factor_form h hp fresh div
  rcases leg with mem|⟨fallback₂,eq⟩
  · obtain ⟨m,miss⟩ := Finset.mem_filter.mp mem
    exact ⟨Nat.prime_of_mem_primeFactors m,fun d => miss (d.trans (sel_spec h n).2.2.2.1)⟩
  · exfalso
    rcases first with mem|⟨fallback₁,_⟩
    · have pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp mem).1
      have dvd : sel a h (n+1) ∣ sel a h n := by
        rw [eq]
        apply Finset.prod_primes_dvd
        · intro q qm
          exact (Nat.prime_of_mem_primeFactors qm).prime
        · intro q qm
          have pp := Nat.prime_of_mem_primeFactors qm
          have d : q ∣ a (n+3) := by
            by_contra miss
            have m : q ∈ newPrimes (a (n+2)) (a (n+3)) :=
              Finset.mem_filter.mpr ⟨qm,miss⟩
            exact Finset.notMem_empty _ (fallback₂ ▸ m)
          rw [born] at d
          rcases pp.dvd_mul.mp d with ds|dp
          · exact ds
          · obtain rfl := (Nat.prime_dvd_prime_iff_eq pp hp).mp dp
            exact False.elim (fresh _ (by omega) (Nat.dvd_of_mem_primeFactors qm))
      have hs := (sel_spec h (n+1)).1
      exact ne (((Nat.dvd_prime pr).mp dvd).resolve_left (by omega)).symm
    · exact ne (double_fallback_selector_eq h hp fresh div fallback₁ fallback₂).symm

end Lag357992Child

namespace Lag357992Child
open Lag357992
open OMA.S_oeis_a357992
variable {a : ℕ → ℕ}

/-- When a selected prime s produces s*p and p drops on the next term,
the exhausted s-multiples cannot compete with the unused prime p. -/
theorem emit_after_prime_carrier (h : IsSeq a) {n p s : ℕ} (hp : p.Prime) (hs : s.Prime)
    (leg : EligibleSelector (a (n+1)) (a (n+2)) s)
    (x : a (n+3)=s*p) (miss : ¬p ∣ a (n+4)) (novel : ∀ j ≤ n+4, a j ≠ p) :
    a (n+5)=p := by
  have pm : p ∈ newPrimes (a (n+3)) (a (n+4)) :=
    Finset.mem_filter.mpr ⟨hp.mem_primeFactors (x ▸ dvd_mul_left _ _) (pos_term h _).ne',miss⟩
  have rule := h.2.2.2 (n+2)
  have cap : a (n+5) ≤ p := rule.2 ⟨hp.pos,novel,Or.inl ⟨p,pm,dvd_refl _⟩⟩
  by_contra ne
  have low : a (n+5) < p := by omega
  rcases rule.1.2.2 with ⟨u,um,ud⟩|⟨empty,_⟩
  · obtain ⟨ux,_⟩ := Finset.mem_filter.mp um
    have up := Nat.prime_of_mem_primeFactors ux
    have dv : u ∣ a (n+3) := Nat.dvd_of_mem_primeFactors ux
    rw [x] at dv
    rcases up.dvd_mul.mp dv with ds|dp
    · have su : s ∣ a (n+5) := (Nat.prime_dvd_prime_iff_eq up hs).mp ds ▸ ud
      have below : a (n+5)<a (n+3) := lt_of_lt_of_le low (x ▸ Nat.le_mul_of_pos_left p hs.pos)
      obtain ⟨j,hj,eq⟩ := smaller_seen h leg (pos_term h _) su below
      exact earlier_ne h (show j<n+5 by omega) eq
    · have pd : p ∣ a (n+5) := (Nat.prime_dvd_prime_iff_eq up hp).mp dp ▸ ud
      exact (Nat.not_le_of_lt low) (Nat.le_of_dvd (pos_term h _) pd)
  · simp [show newPrimes (a (n+3)) (a (n+4))=∅ from empty] at pm

/-- Distinct consecutive prime cofactors force the next term to use the
first cofactor; an unused intermediate multiple then excludes p. -/
theorem prime_pair_drops (h : IsSeq a) {n p r s t : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hs : s.Prime) (rs : r ≠ s) (rp : r ≠ p)
    (x : a (n+1)=r*p) (y : a (n+2)=s*p)
    (ht : 0<t) (st : t<2*p) (free : ∀ j ≤ n+2, a j ≠ r*t) : ¬p ∣ a (n+3) := by
  have miss : ¬r ∣ a (n+2) := by
    rw [y]
    intro d
    rcases hr.dvd_mul.mp d with d|d
    · exact rs ((Nat.prime_dvd_prime_iff_eq hr hs).mp d)
    · exact rp ((Nat.prime_dvd_prime_iff_eq hr hp).mp d)
  have mem : r ∈ newPrimes (a (n+1)) (a (n+2)) :=
    Finset.mem_filter.mpr ⟨hr.mem_primeFactors (x ▸ dvd_mul_right _ _) (pos_term h _).ne',miss⟩
  have rule := h.2.2.2 n
  have bound : a (n+3) ≤ r*t := rule.2 ⟨Nat.mul_pos hr.pos ht,free,Or.inl ⟨r,mem,dvd_mul_right _ _⟩⟩
  have dz : r ∣ a (n+3) := by
    rcases rule.1.2.2 with ⟨u,um,ud⟩|⟨empty,_⟩
    · obtain ⟨ux,uy⟩ := Finset.mem_filter.mp um
      have up := Nat.prime_of_mem_primeFactors ux
      have dvd : u ∣ a (n+1) := Nat.dvd_of_mem_primeFactors ux
      rw [x] at dvd
      rcases up.dvd_mul.mp dvd with d|d
      · exact (Nat.prime_dvd_prime_iff_eq up hr).mp d ▸ ud
      · exact False.elim (uy ((Nat.prime_dvd_prime_iff_eq up hp).mp d ▸ y ▸ dvd_mul_left _ _))
    · simp [empty] at mem
  intro pd
  obtain ⟨k,ek⟩ := dz
  have notr : ¬p ∣ r := fun d => rp ((Nat.prime_dvd_prime_iff_eq hp hr).mp d).symm
  obtain ⟨m,em⟩ := (hp.dvd_mul.mp (ek ▸ pd : p ∣ r*k)).resolve_left notr
  rw [ek] at bound
  have le := Nat.le_of_mul_le_mul_left bound hr.pos
  have mz : 0 < m := by
    by_contra! z
    have pos := pos_term h (n+3)
    simp [ek,em,show m=0 by omega] at pos
  have m1 : m=1 := by
    by_contra ne
    have lb := Nat.mul_le_mul_left p (show 2 ≤ m by omega)
    omega
  exact earlier_ne h (show n+1<n+3 by omega) (by simp [x,ek,em,m1])

/-- A third consecutive carrier has a prime cofactor from the original selector.
No prime greater than p can be introduced by this term. -/
theorem triple_form (h : IsSeq a) {n p : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬ p ∣ a j)
    (d1 : p ∣ a (n+3)) (d2 : p ∣ a (n+4)) (d3 : p ∣ a (n+5)) :
    let u := sel a h (n+2)
    u.Prime ∧ u ∣ sel a h n ∧ u ≠ sel a h (n+1) ∧ a (n+5)=u*p := by
  let r := sel a h n
  let s := sel a h (n+1)
  let u := sel a h (n+2)
  obtain ⟨hs,sr⟩ := joint_new_selector h hp fresh d1 d2
  change s.Prime at hs
  change ¬s ∣ r at sr
  have rd : r ∣ a (n+1) := (sel_spec h n).2.2.1
  have sd : s ∣ a (n+2) := (sel_spec h (n+1)).2.2.1
  have rp : ¬p ∣ r := fun d => fresh _ (by omega) (d.trans rd)
  have x : a (n+3)=r*p := first_factor_form h hp fresh d1
  obtain ⟨y,_,t,ht,pt,tlt,td⟩ := joint_second_form h hp fresh d1 d2
  change a (n+4)=s*p at y
  obtain ⟨w,hw,wd⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 from (sel_spec h n).1.ne')
  have wm : w ∈ newPrimes (a (n+3)) (a (n+4)) := by
    apply Finset.mem_filter.mpr
    refine ⟨hw.mem_primeFactors (x ▸ dvd_mul_of_dvd_left wd p) (pos_term h _).ne',?_⟩
    rw [y]
    intro d
    rcases hw.dvd_mul.mp d with ds|dp
    · exact sr ((Nat.prime_dvd_prime_iff_eq hw hs).mp ds ▸ wd)
    · exact rp ((Nat.prime_dvd_prime_iff_eq hw hp).mp dp ▸ wd)
  have mem : u ∈ newPrimes (a (n+3)) (a (n+4)) := by
    rcases (sel_spec h (n+2)).2.2.2.2 with mem|⟨empty,_⟩
    · exact mem
    · simp [show newPrimes (a (n+3)) (a (n+4))=∅ from empty] at wm
  obtain ⟨ux,uy⟩ := Finset.mem_filter.mp mem
  have hu := Nat.prime_of_mem_primeFactors ux
  have dx : u ∣ a (n+3) := Nat.dvd_of_mem_primeFactors ux
  rw [x] at dx
  have ur : u ∣ r := (hu.dvd_mul.mp dx).resolve_right
    (fun dp => uy ((Nat.prime_dvd_prime_iff_eq hu hp).mp dp ▸ d2))
  have ut : ¬ t ∣ a (n+4) := by
    rw [y]
    intro d
    rcases ht.dvd_mul.mp d with ds|dp
    · exact td _ (by omega) (ds.trans sd)
    · exact pt.ne ((Nat.prime_dvd_prime_iff_eq ht hp).mp dp).symm
  have cap : a (n+5) ≤ u*t := by
    apply (h.2.2.2 (n+2)).2
    refine ⟨Nat.mul_pos hu.pos ht.pos,?_,Or.inl ⟨u,mem,dvd_mul_right _ _⟩⟩
    intro j hj e
    have dv : t ∣ a j := e ▸ dvd_mul_left _ _
    by_cases eq : j=n+4
    · exact ut (eq ▸ dv)
    · exact td j (by omega) dv
  obtain ⟨k,eq⟩ := (sel_spec h (n+2)).2.2.2.1
  change a (n+5)=u*k at eq
  have pu : ¬ p ∣ u := fun d => rp (d.trans ur)
  obtain ⟨m,em⟩ := (hp.dvd_mul.mp (eq ▸ d3 : p ∣ u*k)).resolve_left pu
  rw [eq] at cap
  have le := Nat.le_of_mul_le_mul_left cap hu.pos
  have mz : 0 < m := by
    by_contra! z
    have pos := pos_term h (n+5)
    simp [eq,em,show m=0 by omega] at pos
  have m1 : m=1 := by
    by_contra ne
    have lb := Nat.mul_le_mul_left p (show 2 ≤ m by omega)
    omega
  change u.Prime ∧ u ∣ r ∧ u ≠ s ∧ a (n+5)=u*p
  exact ⟨hu,ur,fun e => sr (e ▸ ur),by simpa [em,m1] using eq⟩

/-- Every joint birth emits the prime after three or four more terms. In
the four-step case the third carrier has only p and an old prime factor. -/
theorem joint_lag_four (h : IsSeq a) {n p : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬ p ∣ a j)
    (d1 : p ∣ a (n+3)) (d2 : p ∣ a (n+4)) :
    a (n+6)=p ∨ (a (n+7)=p ∧ ∀ q, q.Prime → p<q → ¬ q ∣ a (n+5)) := by
  let r := sel a h n
  let s := sel a h (n+1)
  let u := sel a h (n+2)
  have rd : r ∣ a (n+1) := (sel_spec h n).2.2.1
  have sd : s ∣ a (n+2) := (sel_spec h (n+1)).2.2.1
  have x : a (n+3)=r*p := first_factor_form h hp fresh d1
  obtain ⟨y,_,t,ht,pt,tlt,td⟩ := joint_second_form h hp fresh d1 d2
  change a (n+4)=s*p at y
  have hs : s.Prime := (joint_new_selector h hp fresh d1 d2).1
  have sp : s ≠ p := fun e => fresh _ (by omega) (e ▸ sd)
  have big {b : ℕ} (hb : 1 < b) : p < b*p := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hb hp.pos
  have early : ∀ j ≤ n+4, a j ≠ p := by
    intro j hj e
    rcases (show j≤n+2 ∨ j=n+3 ∨ j=n+4 by omega) with j0|rfl|rfl
    · exact fresh _ j0 (e ▸ dvd_refl _)
    · exact (big (b:=r) (sel_spec h n).1).ne (e.symm.trans x)
    · exact (big hs.one_lt).ne (e.symm.trans y)
  by_cases d3 : p ∣ a (n+5)
  swap
  · left
    apply emit_after_prime_carrier (n:=n+1) h hp hs (sel_spec h (n+1)).2.2.2.2 y d3
    intro j hj e
    by_cases eq : j=n+5
    · exact d3 (eq ▸ e ▸ dvd_refl _)
    · exact early j (by omega) e
  obtain ⟨hu,ur,us,z⟩ := triple_form h hp fresh d1 d2 d3
  change u.Prime at hu
  change u ∣ r at ur
  change u ≠ s at us
  change a (n+5)=u*p at z
  have clean {q b : ℕ} (hq : q.Prime) (pq : p < q) (old : ∃ i ≤ n+2, b ∣ a i) :
      ¬ q ∣ b*p := by
    intro hd
    rcases hq.dvd_mul.mp hd with qb|qp
    · obtain ⟨i,hi,hd⟩ := old
      have pre := birth_strict h hp hq pq
      have pos := birth_le h hq (qb.trans hd)
      have b := birth_div h p hp
      exact fresh _ (by omega) b
    · exact pq.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp qp).symm
  have clear : ∀ q, q.Prime → p<q → ¬q ∣ a (n+5) := by
    intro q hq pq
    rw [z]
    exact clean hq pq ⟨n+1,by omega,ur.trans rd⟩
  have free : ∀ j ≤ n+5, a j ≠ s*t := by
    intro j hj e
    have dv : t ∣ a j := e ▸ dvd_mul_left _ _
    rcases (show j≤n+3 ∨ j=n+4 ∨ j=n+5 by omega) with old|rfl|rfl
    · exact td _ old dv
    · exact clean ht pt ⟨n+2,by omega,sd⟩ (y ▸ dv)
    · exact clear t ht pt dv
  have drop := prime_pair_drops (n:=n+3) h hp hs hu us.symm sp y z ht.pos tlt free
  refine Or.inr ⟨?_,clear⟩
  apply emit_after_prime_carrier (n:=n+2) h hp hu (sel_spec h (n+2)).2.2.2.2 z drop
  intro j hj e
  rcases (show j≤n+4 ∨ j=n+5 ∨ j=n+6 by omega) with old|rfl|rfl
  · exact early _ old e
  · exact (big hu.one_lt).ne (e.symm.trans z)
  · exact drop (e ▸ dvd_refl _)

end Lag357992Child

theorem OMA.solution : OMA.R_oeis_a357992_R2.H1 := by
  intro a h n p hp _ fresh db adj
  rcases Lag357992Child.joint_lag_four h hp fresh db adj with he | ⟨he,_⟩
  · exact ⟨n+6,by omega,he⟩
  · exact ⟨n+7,le_rfl,he⟩
