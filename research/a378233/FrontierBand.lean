import ForcedCount
import Mathlib.NumberTheory.Primorial
namespace PrimeGap378233
open OMA.S_oeis_a378233

/-- Five distinct primes in a dyadic window cannot all divide a small product. -/
theorem five_prime_window {k x : ℕ} (kp : 0 < k) (pos : 0 < x) (size : x ≤ k^5) :
    ∃ s : ℕ, k < s ∧ s ≤ 32*k ∧ s.Prime ∧ ¬s ∣ x := by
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
      all_goals apply all _ (by omega) (by omega)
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
  have prod_big : k^5 < S.prod id := by
    rw [Sprod,show k^5 = k*(k*(k*(k*k))) by ring]
    gcongr <;> omega
  exact (Nat.not_le_of_lt prod_big) ((Nat.le_of_dvd pos divides).trans size)


/-- Use a common coarse numerical threshold so the same estimate works
on both the q/128 and the much smaller q/32768 windows. -/
theorem scale_bound {q b : ℕ} (large : 65536^6 ≤ q) (bp : 0 < b) (cap : b ≤ 32768) :
    q^4 ≤ (q/b)^5 := by
  let k := q/b
  have bk : 65536^4 ≤ k := by
    apply (Nat.le_div_iff_mul_le bp).mpr
    exact (Nat.mul_le_mul_left _ cap).trans (le_trans (by decide : 65536^4*32768 ≤ 65536^6) large)
  have eq := Nat.mod_add_div q b
  have rem := Nat.mod_lt q bp
  change q%b+b*k=q at eq
  have m : b*k ≤ 32768*k := Nat.mul_le_mul_right k cap
  have qk : q ≤ 65536*k := by omega
  calc
    q^4 ≤ (65536*k)^4 := Nat.pow_le_pow_left qk _
    _ = 65536^4*k^4 := Nat.mul_pow ..
    _ ≤ k*k^4 := Nat.mul_le_mul_right _ bk
    _ = k^5 := by ring

theorem band_mass {q d : ℕ} (large : 65536^6 ≤ q) (wide : q ≤ 256*d) :
    q^4 < primorial (d-1) := by
  by_contra! low
  have size := low.trans (scale_bound (b:=32768) large (by decide) (by decide))
  have big : 1 ≤ q/32768 := by omega
  obtain ⟨s,_,bound,sp,miss⟩ := five_prime_window big (primorial_pos _) size
  have db : s ≤ d-1 := by omega
  rw [primorial_eq_prod_primesLE] at miss
  exact miss (Finset.dvd_prod_of_mem id (Nat.mem_primesLE.mpr ⟨db,sp⟩))

theorem band_at_birth {k p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (large : 65536^6 ≤ q) (pq : p < q)
    (neighbors : ∀ s, s.Prime → s < q → s ≤ p)
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j) (prior : p ∣ a (k+2)) :
    q < pick k*256 ∧ ((Nat.primesLE q).filter (fun r => pick k < r ∧ r < q)).card ≤ 5 := by
  let d := pick k
  let x := a (k+1)*a (k+2)
  have xp : 0 < x := Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega))
  have bound {i : ℕ} (pos : 0 < i) (ub : i ≤ k+2) :=
    (before_birth hq pos (fun j jp b => fresh j jp (by omega))).1
  have xcap : x ≤ q^4 := by
    have h := Nat.mul_le_mul (bound (i:=k+1) (by omega) (by omega)) (bound (i:=k+2) (by omega) (by omega))
    dsimp [x]; convert h using 1; ring
  have q2 : q ≤ 2*p := by
    obtain ⟨s,sp,ps,sb⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
    by_contra! hi
    exact ps.not_ge (neighbors _ sp (by omega))
  have px : p ∣ x := dvd_mul_of_dvd_right prior _
  have big : 0 < q/128 := by omega
  obtain ⟨s,lo,ub,sp,miss⟩ := five_prime_window big xp (xcap.trans (scale_bound (b:=128) large (by decide) (by decide)))
  have sel : s ≤ d := missing_le_thePrime xp sp hp (by omega) px miss
  have ds : q/128 < d := lo.trans_le sel
  have wide : q < d*256 := by omega
  refine ⟨wide,?_⟩
  let W := (Nat.primesLE q).filter (fun r => d < r ∧ r < p)
  have covers : (Nat.primesLE q).filter (fun r => d < r ∧ r < q) ⊆ insert p W := by
    intro r hr
    obtain ⟨mem,dr,rq⟩ := Finset.mem_filter.mp hr
    have rp := neighbors _ (Nat.mem_primesLE.mp mem).2 rq
    rcases eq_or_lt_of_le rp with eq|lt
    · simp [eq]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨mem,dr,lt⟩)
  have div : W.prod id ∣ x := by
    apply Finset.prod_primes_dvd
    · intro r h; exact (Nat.mem_primesLE.mp (Finset.mem_filter.mp h).1).2.prime
    · intro r h
      obtain ⟨mem,dr,rp⟩ := Finset.mem_filter.mp h
      exact skipped_interval_divides hp (Nat.mem_primesLE.mp mem).2 rp dr px
  have count : W.card ≤ 4 := by
    by_contra! many
    have low : d^W.card ≤ W.prod id := by
      calc
        d^W.card = ∏ _r ∈ W, d := by simp
        _ ≤ W.prod id := Finset.prod_le_prod' (fun r hr => (Finset.mem_filter.mp hr).2.1.le)
    have dp : 0 < d := (output_spec k).1.pos
    have pow := Nat.pow_le_pow_right dp (show 5 ≤ W.card by omega)
    have high := Nat.pow_lt_pow_left ds (by decide : 5 ≠ 0)
    have mass := scale_bound (b:=128) large (by decide) (by decide)
    have upperBound : W.prod id ≤ x := Nat.le_of_dvd xp div
    omega
  have sub := Finset.card_le_card covers
  have card := Finset.card_insert_le p W
  change ((Nat.primesLE q).filter (fun r => d < r ∧ r < q)).card ≤ 5
  omega

end PrimeGap378233
#print axioms PrimeGap378233.band_at_birth
#print axioms PrimeGap378233.band_mass
