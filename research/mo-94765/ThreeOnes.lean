import OMAReductions.R_mo_94765_R1
/-! Credits: the original digit-sum question on MathOverflow, @AlfredMelson for the decimal block and increment lemmas, and @thehalvo for the reflected support obstruction. -/

open OMA.S_mo_94765 OMA.R_mo_94765_R1

/-- For distinct reflected three-one decimal patterns, the smaller input plus
seven separates the two digit sums within the conjectured bound. The inside
digits are at r and r+d, and the leading digit is at 2r+d. -/
theorem reflected_three_ones (r d : ℕ) (hr : 0 < r) (hd : 0 < d) :
    let q := 10^r
    let t := 10^d
    let a := q^2*t + q + 1
    let b := q^2*t + q*t + 1
    let n := a+7
    0 < n ∧ n < b ∧ digitSum (n*a) = 30 ∧ digitSum (n*b) = 21 := by
  let q : ℕ := 10^r
  let t : ℕ := 10^d
  change 0 < q^2*t+q+1+7 ∧ q^2*t+q+1+7 < q^2*t+q*t+1 ∧
    digitSum ((q^2*t+q+1+7)*(q^2*t+q+1)) = 30 ∧
    digitSum ((q^2*t+q+1+7)*(q^2*t+q*t+1)) = 21
  have hq : 10 ≤ q := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) hr
  have ht : 10 ≤ t := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) hd
  have qt : q*t = 10^(r+d) := (pow_add 10 r d).symm
  have wide := Nat.mul_le_mul_left q ht
  have bq (u v : ℕ) (hv : v < q) : digitSum (q*u+v) = digitSum u + digitSum v := ds_block r u v hv
  have bt (u v : ℕ) (hv : v < t) : digitSum (t*u+v) = digitSum u + digitSum v := ds_block d u v hv
  have bqt (u v : ℕ) (hv : v < q*t) : digitSum ((q*t)*u+v) = digitSum u + digitSum v := by
    rw [qt] at hv ⊢
    exact ds_block (r+d) u v hv
  have ds : digitSum (q+10) = 2 := by
    rcases eq_or_lt_of_le hq with he | hl
    · rw [← he]; decide
    · rw [show q+10=q*1+10 by ring, bq _ _ hl]; decide
  refine ⟨by positivity, by nlinarith, ?_, ?_⟩
  · rw [show (q^2*t+q+1+7)*(q^2*t+q+1) =
        q*(q*(t*(q*((q*t)*1+2)+9)+1)+9)+8 by ring]
    repeat first | rw [bq _ _ (by omega)] | rw [bt _ _ (by omega)] | rw [bqt _ _ (by omega)]
    decide
  · rw [show (q^2*t+q+1+7)*(q^2*t+q*t+1) =
        q*(t*(q*((q*t)*(q*1+1)+(q+10))+8)+1)+8 by ring]
    repeat first | rw [bq _ _ (by omega)] | rw [bt _ _ (by omega)] | rw [bqt _ _ (by nlinarith)]
    rw [ds]
    decide

#print axioms reflected_three_ones


open OMA.S_mo_94765 OMA.R_mo_94765_R1
open Finset

private theorem plusPow (x e : ℕ) : digitSum (x+10^e) ≤ digitSum x + 1 := by
  let p := 10^e
  have pos : 0 < p := pow_pos (by decide) _
  have low := Nat.mod_lt x pos
  have split := Nat.div_add_mod x p
  have hx : digitSum x = digitSum (x/p) + digitSum (x%p) := by
    calc
      _ = digitSum (p*(x/p)+x%p) := congrArg digitSum split.symm
      _ = _ := ds_block e _ _ low
  rw [show x+10^e = p*(x/p+1)+x%p by change x+p = _; nlinarith,
      ds_block e _ _ low, hx]
  have h := ds_succ_le (x/p)
  omega

private theorem plusDigits (x e c : ℕ) : digitSum (x+10^e*c) ≤ digitSum x+c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, ←Nat.add_assoc]
    have h := plusPow (x+10^e*c) e
    omega

private theorem digitPoly (f : ℕ → ℕ) (hf : ∀ i, f i < 10) (k : ℕ) :
    (∑ i ∈ range k, 10^i*f i) < 10^k ∧
    digitSum (∑ i ∈ range k, 10^i*f i) = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp [digitSum]
  | succ k ih =>
    simp only [sum_range_succ, pow_succ]
    constructor
    · have h := Nat.mul_le_mul_left (10^k) (show f k ≤ 9 by have := hf k; omega)
      omega
    · rw [add_comm, ds_block k _ _ ih.1, ih.2, ds_small _ (hf k), add_comm]

private theorem indicator (p c i : ℕ) : 10^i*(if i=p then c else 0) =
    if i=p then 10^p*c else 0 := by split <;> simp_all

private theorem smallCarries (r m : ℕ) :
    digitSum ((10^r+9)*(10^m+10^r+1)) ≤ 21 := by
  rw [show (10^r+9)*(10^m+10^r+1) =
    9+10^(r+1)*1+10^(r+r)*1+10^m*9+10^(r+m)*1 by simp [pow_add]; ring]
  have h0 : digitSum 9 = 9 := by decide
  have h1 := plusDigits 9 (r+1) 1
  have h2 := plusDigits (9+10^(r+1)*1) (r+r) 1
  have h3 := plusDigits (9+10^(r+1)*1+10^(r+r)*1) m 9
  have h4 := plusDigits (9+10^(r+1)*1+10^(r+r)*1+10^m*9) (r+m) 1
  omega

private theorem largeNoCarry (r s m : ℕ) (hr : 0 < r) (hs0 : 0 < s) (hrs : r ≠ s) (hrm : r ≠ m) (hs : s < m)
    (hne : r+s ≠ m) : digitSum ((10^r+9)*(10^m+10^s+1)) = 30 := by
  let f (i : ℕ) := (if i=0 then 9 else 0) + (if i=r then 1 else 0) +
    (if i=s then 9 else 0) + (if i=r+s then 1 else 0) +
    (if i=m then 9 else 0) + (if i=r+m then 1 else 0)
  have hf (i : ℕ) : f i < 10 := by
    dsimp [f]
    split_ifs <;> omega
  have h := (digitPoly f hf (r+m+1)).2
  simp only [f, Nat.mul_add, indicator, sum_add_distrib] at h
  simp [Finset.mem_range, show s < r+m+1 by omega, show r+s < r+m+1 by omega,
    show m < r+m+1 by omega, show r < r+m+1 by omega] at h
  convert h using 2
  simp [pow_add]
  ring


theorem equal_length_three_ones (r s m : ℕ) (hr : 0 < r) (hrs : r < s) (hs : s < m) :
    ∃ n : ℕ, 0 < n ∧ n < 10^m+10^s+1 ∧
      digitSum (n*(10^m+10^r+1)) ≠ digitSum (n*(10^m+10^s+1)) := by
  by_cases h : r+s = m
  · let d := s-r
    have hd : 0 < d := by dsimp [d]; omega
    have hr' : r+d=s := by dsimp [d]; omega
    have hm : r+r+d=m := by omega
    have cert := reflected_three_ones r d hr hd
    dsimp only at cert
    have hm' : (10^r)^2 * 10^d = (10:ℕ)^m := by rw [sq, ←pow_add, ←pow_add, hm]
    have hs' : 10^r * 10^d = (10:ℕ)^s := by rw [←pow_add, hr']
    rw [hm', hs'] at cert
    exact ⟨_, cert.1, cert.2.1, by rw [cert.2.2.1, cert.2.2.2]; decide⟩
  · refine ⟨10^r+9, by positivity, ?_, ?_⟩
    · have hl := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hrs.le
      have hm : 10 ≤ (10:ℕ)^m := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (show 1 ≤ m by omega)
      omega
    · have x := smallCarries r m
      rw [largeNoCarry r s m hr (by omega) (by omega) (by omega) hs h]
      omega

#print axioms equal_length_three_ones


/-- In unequal lengths multiply by nine plus the leading power of the larger
input. The endpoint digits collide only in the larger product. -/
theorem unequal_length_three_ones (r m s p : ℕ) (hr : 0 < r) (hrm : r < m)
    (hs : 0 < s) (_hsp : s < p) (hmp : m < p) :
    ∃ n : ℕ, 0 < n ∧ n < 10^p+10^s+1 ∧
      digitSum (n*(10^m+10^r+1)) ≠ digitSum (n*(10^p+10^s+1)) := by
  refine ⟨10^p+9, by positivity, ?_, ?_⟩
  · have h : 10 ≤ (10:ℕ)^s := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hs
    omega
  · have hc := smallCarries p s
    rw [add_comm ((10:ℕ)^s) (10^p)] at hc
    rw [largeNoCarry p r m (by omega) hr (by omega) (by omega) hrm (by omega)]
    omega

#print axioms unequal_length_three_ones

/-- The bounded digit-sum conjecture for any two inputs with exactly three
ones and otherwise zero digits, both ending in one. -/
theorem all_three_ones (r m s p : ℕ) (hr : 0 < r) (hrm : r < m)
    (hs : 0 < s) (hsp : s < p)
    (hab : (10:ℕ)^m+10^r+1 < 10^p+10^s+1) :
    ∃ n : ℕ, 0 < n ∧ n < 10^p+10^s+1 ∧
      digitSum (n*(10^m+10^r+1)) ≠ digitSum (n*(10^p+10^s+1)) := by
  rcases lt_trichotomy m p with h | h | h
  · exact unequal_length_three_ones r m s p hr hrm hs hsp h
  · subst p
    have hrs : r < s := by
      by_contra! hn
      have := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hn
      omega
    exact equal_length_three_ones r s m hr hrs hsp
  · have h1 := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hsp.le
    have h2 := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (show p+1 ≤ m by omega)
    rw [pow_succ] at h2
    have h3 : 0 < (10:ℕ)^p := pow_pos (by decide) _
    have h4 : 0 < (10:ℕ)^r := pow_pos (by decide) _
    omega

#print axioms all_three_ones
