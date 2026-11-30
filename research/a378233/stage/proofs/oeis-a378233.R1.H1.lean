import OMAReductions.R_oeis_a378233_R1
-- A378233 was proposed by David James Sycamore and Michael De Vlieger.
-- Sudharsan Rajendiran supplied its Lean statement.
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
    have dcap : (thePrime (a (k+1)*a (k+2))) ≤ p := by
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
    have free : (thePrime (a (k+1)*a (k+2)))*p ∉ terms k := by
      intro mem
      obtain ⟨j,pos,lt,ej⟩ := history_index mem
      exact fresh j pos (by omega) (ej ▸ dvd_mul_left p _)
    have cap := spec.2 (show (thePrime (a (k+1)*a (k+2)))*p ∈ _ from ⟨Nat.mul_pos prime.pos hp.pos,free,dvd_mul_right ..⟩)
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
namespace PrimeGap378233
open OMA.S_oeis_a378233

theorem before_value {p k : ℕ} (hp : p.Prime)
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬p ∣ a j) : a (k+3) ≤ (thePrime (a (k+1)*a (k+2)))*p := by
  apply (output_spec k).2.2
  refine ⟨Nat.mul_pos (output_spec k).1.pos hp.pos,?_,dvd_mul_right ..⟩
  intro mem
  obtain ⟨j,hj,b,eq⟩ := history_index mem
  exact fresh j hj b (eq ▸ dvd_mul_left p _)

theorem birth_form {q k : ℕ} (hq : q.Prime)
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j) (hit : q ∣ a (k+3)) :
    ((thePrime (a (k+1)*a (k+2)))=q ∧ a (k+3)=q) ∨ ((thePrime (a (k+1)*a (k+2))) ≠ q ∧ a (k+3)=(thePrime (a (k+1)*a (k+2)))*q) := by
  obtain ⟨prime,spec⟩ := output_spec k
  by_cases eq : (thePrime (a (k+1)*a (k+2)))=q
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
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j) (direct : (thePrime (a (k+1)*a (k+2)))=q) :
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


end PrimeGap378233

namespace PrimeGap378233

/-- Five primes in disjoint dyadic intervals already have product exceeding
q⁴. The cutoff is chosen for a short uniform estimate. -/
theorem missing_prime_below_of_le_fourth {q x : ℕ}
    (large : 17179869184 ≤ q) (pos : 0 < x) (size : x ≤ q^4) :
    ∃ p < q, p.Prime ∧ ¬ p ∣ x := by
  let k := q / 64
  have klarge : 128^4 ≤ k := by norm_num; dsimp [k]; omega
  have kp : 0 < k := by norm_num at klarge; omega
  have qcap : q ≤ 128*k := by dsimp [k]; omega
  have small : 32*k < q := by dsimp [k]; omega
  obtain ⟨a,ha,la,ua⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  obtain ⟨b,hb,lb,ub⟩ := Nat.exists_prime_lt_and_le_two_mul (2*k) (by omega)
  obtain ⟨c,hc,lc,uc⟩ := Nat.exists_prime_lt_and_le_two_mul (4*k) (by omega)
  obtain ⟨d,hd,ld,ud⟩ := Nat.exists_prime_lt_and_le_two_mul (8*k) (by omega)
  obtain ⟨e,he,le,ue⟩ := Nat.exists_prime_lt_and_le_two_mul (16*k) (by omega)
  let S : Finset ℕ := {a,b,c,d,e}
  have casesS (t : ℕ) : t ∈ S ↔ t=a ∨ t=b ∨ t=c ∨ t=d ∨ t=e := by simp [S]
  by_contra! all
  have divides : S.prod id ∣ x := by
    apply Finset.prod_primes_dvd
    · intro t ht
      rcases (casesS t).mp ht with rfl|rfl|rfl|rfl|rfl
      all_goals first | exact ha.prime | exact hb.prime | exact hc.prime | exact hd.prime | exact he.prime
    · intro t ht
      rcases (casesS t).mp ht with rfl|rfl|rfl|rfl|rfl
      all_goals apply all _ (by omega)
      all_goals assumption
  have Sprod : S.prod id = a*(b*(c*(d*e))) := by
    have anb : a ≠ b := by omega
    have anc : a ≠ c := by omega
    have and' : a ≠ d := by omega
    have ane : a ≠ e := by omega
    have bnc : b ≠ c := by omega
    have bnd : b ≠ d := by omega
    have bne : b ≠ e := by omega
    have cnd : c ≠ d := by omega
    have cne : c ≠ e := by omega
    have dne : d ≠ e := by omega
    simp [S,anb,anc,and',ane,bnc,bnd,bne,cnd,cne,dne]
  have qpow : q^4 ≤ k^5 := calc
    q^4 ≤ (128*k)^4 := Nat.pow_le_pow_left qcap _
    _ = 128^4*k^4 := Nat.mul_pow ..
    _ ≤ k*k^4 := Nat.mul_le_mul_right _ klarge
    _ = k^5 := by ring
  have prod_big : k^5 < S.prod id := by
    rw [Sprod,show k^5 = k*(k*(k*(k*k))) by ring]
    gcongr <;> omega
  exact (Nat.not_le_of_lt prod_big) ((Nat.le_of_dvd pos divides).trans (size.trans qpow))

end PrimeGap378233
namespace PrimeGap378233
open OMA.S_oeis_a378233

theorem large_prime_birth {q k : ℕ} (hq : q.Prime) (big : 17179869184 ≤ q)
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j) (hit : q ∣ a (k+3)) :
    a (k+3) = (thePrime (a (k+1)*a (k+2)))*q := by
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
  have mem : (thePrime (a (k+1)*a (k+2)))*w ∈ terms k := by
    by_contra no
    have lb := spec.2 (show (thePrime (a (k+1)*a (k+2)))*w ∈ _ from ⟨Nat.mul_pos pp.pos wp,no,dvd_mul_right ..⟩)
    rw [form] at lb
    exact (not_le_of_gt wq) (Nat.le_of_mul_le_mul_left lb pp.pos)
  obtain ⟨j,jp,_,ej⟩ := history_index mem
  have mc : cap < (thePrime (a (k+1)*a (k+2)))*w := by
    have wc : cap+1 ≤ w := Nat.le_mul_of_pos_left _ hm
    exact lt_of_lt_of_le (by omega : cap < w) (Nat.le_mul_of_pos_left _ pp.pos)
  have past : N < j := by
    by_contra! small
    have le : a j ≤ cap := Finset.le_sup (f:=a) (Finset.mem_range.mpr (by omega : j < N+1))
    omega
  exact ⟨j,past,ej ▸ dvd_mul_of_dvd_right (dvd_mul_right m _) _⟩

end PrimeGap378233

theorem OMA.solution : OMA.R_oeis_a378233_R1.H1 := fun _ hm N => PrimeGap378233.multiples_in_every_tail hm N
