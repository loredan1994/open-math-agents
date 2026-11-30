import RadicalHistory

namespace Lag357992
open OMA.S_oeis_a357992
open scoped Classical
variable {a : ℕ → ℕ}

/-- Before a prime q has appeared anywhere as a factor, the unused
candidate d*q bounds every output produced by selector d. -/
theorem prebirth_cap (h : IsSeq a) {q k : ℕ} (hq : 0 < q)
    (absent : ∀ j ≤ k+2, ¬q ∣ a j) : a (k+3) ≤ sel a h k * q := by
  by_contra! bad
  have hs := sel_spec h k
  obtain ⟨j,hj,ej⟩ := smaller_seen h hs.2.2.2.2
    (Nat.mul_pos (by have := hs.1; omega) hq) (dvd_mul_right ..) bad
  exact absent j hj (ej ▸ dvd_mul_left q _)

/-- Let q be a prime below 2p, and suppose q first appears with selector
r while p is still missing as a term. There is an earlier carrier v*p
where v divides r and v itself was the selector, and p does not divide v.
The witness is the first carrier having cofactor dividing r. -/
theorem first_divisor_carrier (h : IsSeq a) {p q n : ℕ} (hp : p.Prime) (p5 : 5 ≤ p)
    (hq : q.Prime) (pq : p < q) (short : q < 2*p)
    (missing : ∀ j ≤ n+2, a j ≠ p) (fresh : ∀ j ≤ n+2, ¬q ∣ a j)
    (born : q ∣ a (n+3)) :
    ∃ k v, k+3 ≤ n+2 ∧ v ∣ sel a h n ∧ ¬p ∣ v ∧
      a (k+3) = v*p ∧ sel a h k = v ∧
      ∀ j < k+3, ∀ u, u ∣ sel a h n → a j ≠ u*p := by
  let r := sel a h n
  have R := sel_spec h n
  have first := first_factor_form h hq fresh born
  have lt : r*p < a (n+3) := first ▸ Nat.mul_lt_mul_of_pos_left pq (by have := R.1; dsimp [r]; omega)
  obtain ⟨i,hi,ei⟩ := smaller_seen h R.2.2.2.2 (Nat.mul_pos (by have := R.1; omega) hp.pos)
    (dvd_mul_right ..) lt
  let P := fun j => ∃ v, v ∣ r ∧ a j = v*p
  have ex : ∃ j, P j := ⟨i,r,dvd_refl _,ei⟩
  let j := Nat.find ex
  have ji : j ≤ i := Nat.find_min' ex ⟨r,dvd_refl _,ei⟩
  have early : ∀ l < j, ¬P l := fun l hl => Nat.find_min ex hl
  obtain ⟨v,vr,ev⟩ := Nat.find_spec ex
  change a j = v*p at ev
  have vp : 0 < v := by
    by_contra! no
    have pos := pos_term h j
    simp [ev, show v=0 by omega] at pos
  have mx : p ≤ a j := ev ▸ Nat.le_mul_of_pos_left p vp
  have j3 : 3 ≤ j := by
    by_contra! sm
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with eq|eq|eq <;>
      simp [eq,h.1,h.2.1,h.2.2.1] at mx <;> omega
  obtain ⟨k,ek⟩ : ∃ k, j=k+3 := ⟨j-3,by omega⟩
  have x : a (k+3) = v*p := ek ▸ ev
  let d := sel a h k
  have S := sel_spec h k
  have dv : d ∣ v*p := x ▸ S.2.2.2.1
  have dp : ¬p ∣ d := by
    intro pd
    obtain ⟨u,eu⟩ := pd
    have du : d = u*p := eu.trans (mul_comm _ _)
    have uv : u ∣ v := (Nat.mul_dvd_mul_iff_right hp.pos).mp (du ▸ dv)
    rcases S.2.2.2.2 with mem|⟨_,radical⟩
    · have hd := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp mem).1
      have hd' : d.Prime := hd
      have pd' : p = d := (Nat.prime_dvd_prime_iff_eq hp hd').mp (eu ▸ dvd_mul_right _ _)
      have low : p < a (k+3) := by
        have neq := missing (k+3) (by omega)
        have p_le : p ≤ a (k+3) := ek ▸ mx
        omega
      obtain ⟨l,hl,el⟩ := smaller_seen h (Or.inl mem) hp.pos (pd' ▸ dvd_refl d) low
      exact missing l (by omega) el
    · obtain ⟨l,hl,el⟩ := radical_seen h (k+1)
      have rd : d = rad (a (k+1)) := radical
      exact early l (by omega) ⟨u,uv.trans vr,el.trans (rd.symm.trans du)⟩
  have Dv : d ∣ v := (hp.coprime_iff_not_dvd.mpr dp).symm.dvd_of_dvd_mul_right dv
  obtain ⟨w,ew⟩ := Dv
  have cap := prebirth_cap h hq.pos (k:=k) (fun l hl => fresh l (by omega))
  change a (k+3) ≤ d*q at cap
  rw [x,ew,Nat.mul_assoc] at cap
  have wp := Nat.le_of_mul_le_mul_left cap (show 0 < d by have := S.1; dsimp [d]; omega)
  have w1 : w = 1 := by
    have nz : w ≠ 0 := by rintro rfl; simp [ew] at vp
    by_contra ne
    have low := Nat.mul_le_mul_right p (show 2 ≤ w by omega)
    omega
  have eq : v = d := by simpa [w1] using ew
  exact ⟨k,v,by omega,vr,eq ▸ dp,x,eq.symm,fun l hl u ur el =>
    early l (by omega) ⟨u,ur,el⟩⟩

 /-- A minimal carrier through a composite selector requires an earlier
use of that very selector. One can give the earlier output explicitly:
v times the largest power of its least prime factor strictly below p. -/
theorem repeated_composite_selector (h : IsSeq a) {p k v : ℕ} (hp : p.Prime)
    (x : a (k+3)=v*p) (pick : sel a h k=v) (pnv : ¬p ∣ v) (comp : ¬v.Prime)
    (minimal : ∀ j < k+3, ∀ u, u ∣ v → a j ≠ u*p) :
    ∃ l < k, sel a h l = v ∧
      a (l+3) = v * v.minFac ^ (Nat.log v.minFac p) := by
  let s := v.minFac
  let e := Nat.log s p
  let t := s^e
  have V := sel_spec h k
  rw [pick] at V
  have sv : s ∣ v := Nat.minFac_dvd _
  have hs : s.Prime := Nat.minFac_prime V.1.ne'
  have tl : t ≤ p := Nat.pow_log_le_self s hp.ne_zero
  have tn : t ≠ p := by
    intro eq
    have dv : p ∣ s^e := eq.symm ▸ dvd_refl _
    exact pnv ((hp.dvd_of_dvd_pow dv).trans sv)
  have lt : t < p := lt_of_le_of_ne tl tn
  have cap : p < t*s := by simpa only [t,e,pow_succ] using Nat.lt_pow_succ_log_self hs.one_lt p
  have tp : 0<t := pow_pos hs.pos _
  have low : v*t < a (k+3) := x ▸ Nat.mul_lt_mul_of_pos_left lt (by have := V.1; omega)
  obtain ⟨j,hj,ej⟩ := smaller_seen h V.2.2.2.2 (Nat.mul_pos (by have := V.1; omega) tp)
    (dvd_mul_right ..) low
  have vv : 3 < v := by
    have ht := V.1
    by_contra! sm
    rcases (show v=2 ∨ v=3 by omega) with rfl|rfl
    · exact comp Nat.prime_two
    · exact comp Nat.prime_three
  have j3 : 3 ≤ j := by
    have upper : v ≤ a j := ej ▸ Nat.le_mul_of_pos_right v tp
    by_contra! sm
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with eq|eq|eq <;>
      simp [eq,h.1,h.2.1,h.2.2.1] at upper <;> omega
  obtain ⟨l,el⟩ : ∃ l, j=l+3 := ⟨j-3,by omega⟩
  have y : a (l+3)=v*t := el ▸ ej
  let d := sel a h l
  have D := sel_spec h l
  have dv : d ∣ v := by
    apply (D.2.1.dvd_pow_iff_dvd (n:=e+1) (by omega)).mp
    rw [pow_succ']
    exact D.2.2.2.1.trans (y ▸ Nat.mul_dvd_mul_left v (pow_dvd_pow_of_dvd sv e))
  have u : a (l+3) ≤ d*p := by
    by_contra! large
    obtain ⟨m,hm,em⟩ := smaller_seen h D.2.2.2.2 (Nat.mul_pos (by have := D.1; omega) hp.pos)
      (dvd_mul_right ..) large
    exact minimal m (by omega) d dv em
  have deq : d = v := by
    obtain ⟨c,ec⟩ := dv
    by_contra ne
    have c2 : 2≤c := by
      by_contra! sm
      rcases (show c=0 ∨ c=1 by omega) with rfl|rfl <;> simp_all
    have sc : s ≤ c := Nat.minFac_le_of_dvd c2 (ec ▸ dvd_mul_left _ _)
    have b := Nat.mul_le_mul_left t sc
    rw [y,ec,Nat.mul_assoc] at u
    have a' := Nat.le_of_mul_le_mul_left u (show 0 < d by have := D.1; dsimp [d]; omega)
    rw [Nat.mul_comm c t] at a'
    omega
  exact ⟨l,by omega,deq,y⟩

/-- Either a semiprime carrying p is present before q arrives, or some
p-free composite divisor of the arriving selector was used for two earlier
radical fallbacks, with both output values prescribed. -/
theorem composite_birth_obstruction (h : IsSeq a) {p q n : ℕ} (hp : p.Prime)
    (p5 : 5 ≤ p) (hq : q.Prime) (pq : p < q) (short : q < 2*p)
    (missing : ∀ j ≤ n+2, a j ≠ p) (fresh : ∀ j ≤ n+2, ¬q ∣ a j)
    (born : q ∣ a (n+3)) :
    ∃ k v, k+3 ≤ n+2 ∧ v ∣ sel a h n ∧ ¬p ∣ v ∧ a (k+3)=v*p ∧
      sel a h k=v ∧ (v.Prime ∨ (¬v.Prime ∧ ∃ l < k, sel a h l=v ∧
        a (l+3) = v * v.minFac ^ (Nat.log v.minFac p))) := by
  obtain ⟨k,v,hk,vr,nd,eq,sv,minimal⟩ := first_divisor_carrier h hp p5 hq pq short missing fresh born
  refine ⟨k,v,hk,vr,nd,eq,sv,?_⟩
  by_cases pr : v.Prime
  · exact Or.inl pr
  · exact Or.inr ⟨pr,repeated_composite_selector h hp eq sv nd pr
      (fun j hj u uv => minimal j hj u (uv.trans vr))⟩

end Lag357992
#print axioms Lag357992.first_divisor_carrier

#print axioms Lag357992.repeated_composite_selector

#print axioms Lag357992.composite_birth_obstruction
