import OMAStatements.S_oeis_a357994

namespace PrimePermutation.Introduction
open OMA.S_oeis_a357994

theorem firstNew_self {q : ℕ} {l : List ℕ} (h : q ∉ l) : firstNew q l = q := by
  unfold firstNew
  rw [List.range_succ_eq_map]
  simp [h]

/-- A globally new prime can first enter the history only as the cofactor of
the selected least unused multiple. Every smaller prime is already a factor. -/
theorem fresh_cofactor {r q v : ℕ} {l : List ℕ} (hr : 0 < r)
    (hq : q.Prime) (rv : r ∣ v) (qv : q ∣ v) (hv : 0 < v) (qr : ¬ q ∣ r)
    (fresh : ∀ w ∈ l, ¬ q ∣ w)
    (minimal : ∀ k, 0 < k → r*k < v → r*k ∈ l) :
    v = r*q ∧ ∀ p, 0 < p → p < q → ∃ w ∈ l, p ∣ w := by
  obtain ⟨k,rfl⟩ := rv
  have hk : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hv
  have qk := (hq.dvd_mul.mp qv).resolve_left qr
  have le := Nat.le_of_dvd hk qk
  have eq : k = q := by
    by_contra h
    have lt : q < k := by omega
    exact fresh (r*q) (minimal _ hq.pos (Nat.mul_lt_mul_of_pos_left lt hr)) (dvd_mul_left q r)
  subst k
  exact ⟨rfl,fun p hp lt => ⟨r*p,minimal _ hp (Nat.mul_lt_mul_of_pos_left lt hr),dvd_mul_left p r⟩⟩

theorem single_factor {r q x : ℕ} {l : List ℕ} (hr : 1 < r) (rx : r ∣ x)
    (hq : q.Prime) (qx : ¬ q ∣ x) :
    nxt (r*q :: x :: l) = firstNew q (r*q :: x :: l) := by
  let cs := (List.range (r*q+1)).filter (fun p => decide (p.Prime ∧ p ∣ r*q ∧ ¬ p ∣ x))
  have qsmall : q < r*q := by simpa using Nat.mul_lt_mul_of_pos_right hr hq.pos
  have cq : cs = [q] := by
    apply List.perm_singleton.mp
    apply (List.perm_ext_iff_of_nodup (List.Nodup.filter _ List.nodup_range) (by simp)).mpr
    intro p
    simp only [List.mem_filter,List.mem_range,decide_eq_true_eq,List.mem_singleton]
    constructor
    · rintro ⟨_,hp,hd,hn⟩
      exact (Nat.prime_dvd_prime_iff_eq hp hq).mp ((hp.dvd_mul.mp hd).resolve_left (fun e => hn (e.trans rx)))
    · rintro rfl
      exact ⟨by omega,hq,dvd_mul_left _ _,qx⟩
  unfold nxt
  change (if cs.isEmpty then _ else (cs.map (fun p => firstNew p (r*q :: x :: l))).foldr max 0) = _
  rw [cq]
  simp

theorem next_prime {r q x : ℕ} {l : List ℕ} (hr : 1 < r) (rx : r ∣ x)
    (hq : q.Prime) (qx : ¬ q ∣ x) (notmem : q ∉ l) :
    nxt (r*q :: x :: l) = q := by
  have qsmall : q < r*q := by simpa using Nat.mul_lt_mul_of_pos_right hr hq.pos
  have ne : q ≠ x := fun h => qx (h ▸ dvd_refl _)
  have no : q ∉ r*q :: x :: l := by simp [qsmall.ne,ne,notmem]
  exact (single_factor hr rx hq qx).trans (firstNew_self no)

theorem second_multiple {q : ℕ} {l : List ℕ} (one : q ∈ l) (two : 2*q ∉ l) :
    firstNew q l = 2*q := by
  obtain ⟨k,hk⟩ : ∃ k, l.length = k+1 := by
    cases l <;> simp_all
  unfold firstNew
  rw [hk, List.range_succ_eq_map, List.range_succ_eq_map (n:=k)]
  simp only [List.map_cons, Nat.zero_add, Nat.mul_one]
  have no : q*2 ∉ l := by simpa [Nat.mul_comm] using two
  simp [one,no,Nat.mul_comm] at *

/-- After the first occurrence of the prime itself, the algorithm falls back
to multiples of it. If 2q has not yet appeared, it is selected next. -/
theorem following_prime {q r : ℕ} {l : List ℕ} (hq : q.Prime)
    (two : 2*q ∉ q :: r*q :: l) :
    nxt (q :: r*q :: l) = 2*q := by
  let cs := (List.range (q+1)).filter (fun p => decide (p.Prime ∧ p ∣ q ∧ ¬ p ∣ r*q))
  have empty : cs = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p _
    simp only [decide_eq_true_eq, not_and]
    exact fun _ h => not_not.mpr (h.trans (dvd_mul_left _ _))
  unfold nxt
  change (if cs.isEmpty then _ else _) = _
  rw [empty]
  simp [hq,second_multiple (by simp : q ∈ q :: r*q :: l) two]

theorem selects_two {q : ℕ} {l : List ℕ} (hq : q.Prime) (large : 2 < q) :
    nxt (2*q :: q :: l) = firstNew 2 (2*q :: q :: l) := by
  rw [Nat.mul_comm 2 q]
  apply single_factor (by omega) (dvd_refl q) Nat.prime_two
  exact fun h => (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h |> (by omega : 2 ≠ q)

end PrimePermutation.Introduction
#print axioms PrimePermutation.Introduction.fresh_cofactor
#print axioms PrimePermutation.Introduction.next_prime

#print axioms PrimePermutation.Introduction.following_prime
#print axioms PrimePermutation.Introduction.selects_two
