import OMAReductions.R_oeis_a357994_R1
-- David Sycamore proposed the sequence; max-otc registered the statement.
-- perturbedmuffin previously discussed the EKG analogy in desk note 615177.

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


namespace PrimePermutation.Coverage

/-- Injectivity on the positive indices makes every bounded set of values
eventually disappear. Values at index zero have no bearing on this fact. -/
theorem eventually_above {a : ℕ → ℕ} (hinj : Set.InjOn a (Set.Ici 1)) (B : ℕ) :
    ∃ N : ℕ, ∀ i ≥ N, B < a i := by
  have avoids (m : ℕ) : ∃ N : ℕ, ∀ i ≥ N, a i ≠ m := by
    by_cases h : ∃ i : ℕ, 1 ≤ i ∧ a i = m
    · obtain ⟨j,hj,rfl⟩ := h
      refine ⟨j+1,fun i hi he => ?_⟩
      have eq := hinj (show i ∈ Set.Ici 1 by change 1 ≤ i; omega) hj he
      omega
    · exact ⟨1,fun i hi he => h ⟨i,hi,he⟩⟩
  induction B with
  | zero =>
    obtain ⟨N,hN⟩ := avoids 0
    exact ⟨N,fun i hi => Nat.pos_of_ne_zero (hN i hi)⟩
  | succ b ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := avoids (b+1)
    refine ⟨max N M,fun i hi => ?_⟩
    have h₁ := hN i (by omega)
    have h₂ := hM i (by omega)
    omega

/-- Once the selected least unused multiple of r exceeds m, every smaller
positive multiple of r has already occurred. Here sel i selects a i. -/
theorem hit_of_large_selection {a sel : ℕ → ℕ} {r m : ℕ}
    (minimal : ∀ i, 3 ≤ i → ∀ k, 0 < k → sel i ∣ k → k < a i →
      ∃ j, 1 ≤ j ∧ j < i ∧ a j = k)
    (hm : 0 < m) (hd : r ∣ m)
    (large : ∃ i, 3 ≤ i ∧ sel i = r ∧ m < a i) :
    ∃ j, 1 ≤ j ∧ a j = m := by
  obtain ⟨i,hi,hr,hb⟩ := large
  obtain ⟨j,hj,_,he⟩ := minimal i hi m hm (hr ▸ hd) hb
  exact ⟨j,hj,he⟩

theorem multiples_of_recurrent_selector {a sel : ℕ → ℕ} {r : ℕ}
    (hinj : Set.InjOn a (Set.Ici 1))
    (minimal : ∀ i, 3 ≤ i → ∀ k, 0 < k → sel i ∣ k → k < a i →
      ∃ j, 1 ≤ j ∧ j < i ∧ a j = k)
    (recurs : ∀ N : ℕ, ∃ i ≥ N, sel i = r)
    {m : ℕ} (hm : 0 < m) (hd : r ∣ m) : ∃ j, 1 ≤ j ∧ a j = m := by
  obtain ⟨N,hN⟩ := eventually_above hinj m
  obtain ⟨i,hi,hr⟩ := recurs (max 3 N)
  exact hit_of_large_selection minimal hm hd ⟨i,by omega,hr,hN i (by omega)⟩

/-- A nontrivial squarefree divisor of a prime power can only be its prime. -/
theorem selector_of_power {p r k : ℕ} (hp : p.Prime) (hr : 1 < r)
    (hs : Squarefree r) (hd : r ∣ p^k) : r = p := by
  have hk : k ≠ 0 := by rintro rfl; simp at hd; omega
  exact ((Nat.dvd_prime hp).mp ((hs.dvd_pow_iff_dvd hk).mp hd)).resolve_left (by omega)

/-- Arbitrarily large *pure* powers suffice to cover every multiple of p. -/
theorem multiples_of_powers {a sel : ℕ → ℕ} {p : ℕ} (hp : p.Prime)
    (selector : ∀ i, 3 ≤ i → 1 < sel i ∧ Squarefree (sel i) ∧ sel i ∣ a i)
    (minimal : ∀ i, 3 ≤ i → ∀ k, 0 < k → sel i ∣ k → k < a i →
      ∃ j, 1 ≤ j ∧ j < i ∧ a j = k)
    (powers : ∀ B : ℕ, ∃ i k : ℕ, 3 ≤ i ∧ B < p^k ∧ a i = p^k)
    {m : ℕ} (hm : 0 < m) (hd : p ∣ m) : ∃ j, 1 ≤ j ∧ a j = m := by
  obtain ⟨i,k,hi,large,he⟩ := powers m
  obtain ⟨hr,hs,d⟩ := selector i hi
  exact hit_of_large_selection minimal hm hd
    ⟨i,hi,selector_of_power hp hr hs (he ▸ d),he ▸ large⟩

/-- Once evens are known and one is the initial value, the remaining
surjectivity question is whether arbitrarily large powers of odd primes occur. -/
theorem surj_of_odd_powers {a sel : ℕ → ℕ} (initial : a 1 = 1)
    (selector : ∀ i, 3 ≤ i → 1 < sel i ∧ Squarefree (sel i) ∧ sel i ∣ a i)
    (minimal : ∀ i, 3 ≤ i → ∀ k, 0 < k → sel i ∣ k → k < a i →
      ∃ j, 1 ≤ j ∧ j < i ∧ a j = k)
    (evens : ∀ m : ℕ, 0 < m → 2 ∣ m → ∃ j, 1 ≤ j ∧ a j = m)
    (oddPowers : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ B : ℕ,
      ∃ i k : ℕ, 3 ≤ i ∧ B < p^k ∧ a i = p^k) :
    Set.SurjOn a (Set.Ici 1) (Set.Ici 1) := by
  intro m hm
  change 1 ≤ m at hm
  by_cases h : m = 1
  · exact ⟨1,by simp,initial.trans h.symm⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
  by_cases h₂ : p = 2
  · exact evens m hm (h₂ ▸ hd)
  · exact multiples_of_powers hp selector minimal (oddPowers p hp h₂) hm hd
end PrimePermutation.Coverage

namespace Sycamore357994
open OMA.S_oeis_a357994

def NewDiv (x y p : ℕ) : Prop := p.Prime ∧ p ∣ x ∧ ¬ p ∣ y

def Legal (x y r : ℕ) : Prop :=
  NewDiv x y r ∨ ((∀ p, ¬ NewDiv x y p) ∧ r = x.primeFactors.prod id)

private theorem maximum_in (l : List ℕ) (hn : l ≠ []) : l.foldr max 0 ∈ l := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    by_cases he : xs = []
    · simp [he]
    · have h := ih he
      simp only [List.foldr_cons,List.mem_cons]
      by_cases le : xs.foldr max 0 ≤ x
      · exact Or.inl (max_eq_left le)
      · exact Or.inr (by simpa [max_eq_right (by omega : x ≤ xs.foldr max 0)] using h)

theorem selector_sq {x y : ℕ} (hx : 1 < x) (l : List ℕ) :
    ∃ r, 1 < r ∧ Squarefree r ∧ r ∣ x ∧
      nxt (x::y::l) = firstNew r (x::y::l) ∧ Legal x y r := by
  let c := (List.range (x+1)).filter (fun p => decide (p.Prime ∧ p ∣ x ∧ ¬ p ∣ y))
  have mem (p : ℕ) : p ∈ c ↔ NewDiv x y p := by
    simp only [c,List.mem_filter,List.mem_range,decide_eq_true_eq,NewDiv]
    constructor
    · exact And.right
    · exact fun h => ⟨by have := Nat.le_of_dvd (by omega : 0<x) h.2.1; omega,h⟩
  by_cases hc : c = []
  · refine ⟨_,Nat.one_lt_radical_iff.mpr hx,UniqueFactorizationMonoid.squarefree_radical,?_,?_,?_⟩
    · simpa [Nat.radical_eq_prod_primeFactors] using Nat.prod_primeFactors_dvd x
    · change (if c.isEmpty then _ else _) = _
      simp [hc,Nat.radical_eq_prod_primeFactors]
    · refine Or.inr ⟨?_,Nat.radical_eq_prod_primeFactors⟩
      intro p hp
      simpa [hc] using (mem p).mpr hp
  · let vs := c.map (fun p => firstNew p (x::y::l))
    have hv : vs ≠ [] := by simpa [vs] using hc
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp (maximum_in vs hv)
    have h := (mem r).mp hr
    refine ⟨r,h.1.one_lt,h.1.squarefree,h.2.1,?_,Or.inl h⟩
    change (if c.isEmpty then _ else vs.foldr max 0) = _
    simpa [List.isEmpty_iff,hc] using eq.symm

theorem pair_values (k : ℕ) : ∃ l, seqList k = a (k+2) :: a (k+1) :: l ∧ 1 < a (k+2) := by
  obtain ⟨x,y,l,he,hx⟩ := pair_form k
  have head (j : ℕ) : a (j+2) = (seqList j).headD 0 := by simp [a]
  have hh : a (k+2) = x := by rw [head,he]; rfl
  have prev : a (k+1) = y := by
    cases k with
    | zero => simp [seqList] at he; obtain ⟨_,hy,_⟩ := he; exact hy
    | succ k =>
      obtain ⟨u,v,rest,ek,_⟩ := pair_form k
      simp [seqList,ek] at he
      rw [show k+1+1 = k+2 by omega,head,ek]
      exact he.2.1
  exact ⟨l,by simpa [hh,prev] using he,hh ▸ hx⟩

private theorem choose_selector (i : ℕ) (hi : 3 ≤ i) :
    ∃ r, 1 < r ∧ Squarefree r ∧ r ∣ a (i-1) ∧
      a i = firstNew r (seqList (i-3)) ∧ Legal (a (i-1)) (a (i-2)) r := by
  obtain ⟨l,h,hx⟩ := pair_values (i-3)
  have h1 : i-3+2 = i-1 := by omega
  have h2 : i-3+1 = i-2 := by omega
  rw [h1,h2] at h
  rw [h1] at hx
  obtain ⟨r,hr,hs,rd,eq,hl⟩ := selector_sq (y:=a (i-2)) hx l
  refine ⟨r,hr,hs,rd,?_,hl⟩
  have hv := step_value (i-3)
  rw [Nat.sub_add_cancel hi] at hv
  rwa [hv,h]

noncomputable def sel (i : ℕ) : ℕ :=
  if h : 3 ≤ i then (choose_selector i h).choose else 1

theorem sel_spec {i : ℕ} (hi : 3 ≤ i) :
    1 < sel i ∧ Squarefree (sel i) ∧ sel i ∣ a (i-1) ∧
      a i = firstNew (sel i) (seqList (i-3)) := by
  rw [sel,dif_pos hi]
  obtain ⟨hr,hs,hd,he,_⟩ := (choose_selector i hi).choose_spec
  exact ⟨hr,hs,hd,he⟩

theorem sel_legal {i : ℕ} (hi : 3 ≤ i) : Legal (a (i-1)) (a (i-2)) (sel i) := by
  rw [sel,dif_pos hi]
  exact (choose_selector i hi).choose_spec.2.2.2.2

theorem sel_dvd {i : ℕ} (hi : 3 ≤ i) : sel i ∣ a i := by
  obtain ⟨hr,_,_,he⟩ := sel_spec hi
  obtain ⟨k,_,eq,_,_⟩ := first_spec (by omega : 0 < sel i) (seqList (i-3))
  exact ⟨k,he.trans eq⟩

theorem sel_minimal (i : ℕ) (hi : 3 ≤ i) (m : ℕ) (hm : 0 < m)
    (hd : sel i ∣ m) (hlt : m < a i) : ∃ j, 1 ≤ j ∧ j < i ∧ a j = m := by
  obtain ⟨hr,_,_,he⟩ := sel_spec hi
  obtain ⟨t,ht,eval,_,smaller⟩ := first_spec (by omega : 0 < sel i) (seqList (i-3))
  obtain ⟨k,rfl⟩ := hd
  rw [he,eval] at hlt
  have hk : k < t := Nat.lt_of_mul_lt_mul_left hlt
  have hpos : 0 < k := by by_contra! h; simp [show k = 0 by omega] at hm
  obtain ⟨j,hj,hb,ej⟩ := history_index (smaller k hpos hk)
  exact ⟨j,hj,by omega,ej⟩
end Sycamore357994

namespace Sycamore357994
open OMA.S_oeis_a357994 PrimePermutation.Introduction
open scoped Classical

/-- Prefix k contains some term having q as a prime factor. -/
def OccursFactor (q k : ℕ) : Prop := ∃ w ∈ seqList k, q ∣ w

private theorem initial_factor {q : ℕ} (qt : 2 < q) :
    ¬ OccursFactor q 0 := by
  rintro ⟨w,hw,hd⟩
  change w ∈ [2,1] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl <;> have := Nat.le_of_dvd (by decide) hd <;> omega

/-- Detect exactly what happens when a prime first enters an increasing history. -/
theorem intro_prefix
    (pairs : ∀ k, ∃ x y l, seqList k = x::y::l ∧ 1 < x)
    (step : ∀ k, a (k+3) = nxt (seqList k))
    {q k : ℕ} (hq : q.Prime) (absent : ¬ OccursFactor q k)
    (seen : OccursFactor q (k+1)) :
    a (k+4) = q ∧ ∀ p : ℕ, 0 < p → p < q → OccursFactor p k := by
  obtain ⟨x,y,l,he,hx⟩ := pairs k
  have fresh : ∀ w ∈ x::y::l, ¬ q ∣ w := fun w hw hd => absent ⟨w,he ▸ hw,hd⟩
  have qx := fresh x (by simp)
  have hd : q ∣ nxt (x::y::l) := by
    obtain ⟨w,hw,dw⟩ := seen
    simp only [seqList,he,List.mem_cons] at hw
    rcases hw with rfl|rfl|rfl|ws
    · exact dw
    · exact False.elim (qx dw)
    · exact False.elim (fresh _ (by simp) dw)
    · exact False.elim (fresh _ (by simp [ws]) dw)
  obtain ⟨r,hr,rx,sel⟩ := selector hx (y:=y) l
  obtain ⟨u,hu,eq,_,min⟩ := first_spec (by omega : 0 < r) (x::y::l)
  have e := sel.trans eq
  have ⟨val,prev⟩ := fresh_cofactor (r:=r) (by omega) hq (e ▸ dvd_mul_right r u)
    hd (e ▸ Nat.mul_pos (by omega) hu) (fun h => qx (h.trans rx)) fresh (by
      intro j hj hlt
      rw [e] at hlt
      exact min j hj ((Nat.mul_lt_mul_left (by omega : 0 < r)).mp hlt))
  constructor
  · change a ((k+1)+3) = q
    rw [step,seqList,he,val]
    exact next_prime hr rx hq qx (by intro mem; exact fresh q (by simp [mem]) (dvd_refl _))
  · intro p hp pq
    simpa only [OccursFactor,he] using prev p hp pq

/-- The least prefix containing a factor q is three positions below its first
prime term in the zero-based prefix convention (a(1),a(2) form prefix zero). -/
theorem factor_first_spec
    (pairs : ∀ k, ∃ x y l, seqList k = x::y::l ∧ 1 < x)
    (step : ∀ k, a (k+3) = nxt (seqList k))
    {q : ℕ} (hq : q.Prime) (qt : 2 < q) (existsF : ∃ k, OccursFactor q k) :
    a (Nat.find existsF + 3) = q ∧
    ∀ p : ℕ, 0 < p → p < q → ∃ t < Nat.find existsF, OccursFactor p t := by
  classical
  have seen := Nat.find_spec existsF
  generalize he : Nat.find existsF = t at seen ⊢
  cases t with
  | zero => exact False.elim (initial_factor qt seen)
  | succ k =>
    have absent : ¬ OccursFactor q k := Nat.find_min existsF (by omega)
    obtain ⟨val,prev⟩ := intro_prefix pairs step hq absent seen
    exact ⟨val,fun p hp pq => ⟨k,Nat.lt_succ_self _,prev p hp pq⟩⟩

theorem ordered_of_injective
    (pairs : ∀ k, ∃ x y l, seqList k = x::y::l ∧ 1 < x)
    (step : ∀ k, a (k+3) = nxt (seqList k))
    (hist : ∀ k, seqList k = ((List.range (k+2)).map (fun i => a (i+1))).reverse)
    (inj : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i=j) :
    ∀ p q : ℕ, p.Prime → q.Prime → p < q →
      ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = p → a j = q → i < j := by
  classical
  intro p q hp hq pq i j hi hj ei ej
  have qt : 2 < q := lt_of_le_of_lt hp.two_le pq
  have eQ : ∃ k, OccursFactor q k := by
    refine ⟨j, q, ?_, dvd_refl _⟩
    rw [hist,List.mem_reverse,List.mem_map]
    exact ⟨j-1,List.mem_range.mpr (by omega),by simpa [Nat.sub_add_cancel hj] using ej⟩
  obtain ⟨qindex,prior⟩ := factor_first_spec pairs step hq qt eQ
  have je := inj j (Nat.find eQ+3) hj (by omega) (ej.trans qindex.symm)
  by_cases two : p=2
  · have base : a 2=2 := by decide +kernel
    have ie := inj i 2 hi (by decide) (ei.trans (two.trans base.symm))
    omega
  · obtain ⟨t,lt,mem⟩ := prior p hp.pos pq
    have eP : ∃ k, OccursFactor p k := ⟨t,mem⟩
    have lt' := lt_of_le_of_lt (Nat.find_min' eP mem) lt
    have pt : 2 < p := by have := hp.two_le; omega
    have pi := (factor_first_spec pairs step hp pt eP).1
    have ie := inj i (Nat.find eP+3) hi (by omega) (ei.trans pi.symm)
    omega

theorem prime_order :
    ∀ p q : ℕ, p.Prime → q.Prime → p < q →
      ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = p → a j = q → i < j :=
  ordered_of_injective pair_form step_value history_eq (fun _ _ hi hj h => positive_inj hi hj h)

end Sycamore357994

namespace Sycamore357994
open OMA.S_oeis_a357994 PrimePermutation.Coverage

theorem factor_bound {B r v : ℕ} (hs : Squarefree r) (rv : r ∣ v)
    (bound : ∀ p, p.Prime → p ∣ v → p ≤ B) : r ≤ primorial B := by
  rw [← Nat.prod_primeFactors_of_squarefree hs]
  apply Nat.le_of_dvd (primorial_pos _)
  apply Finset.prod_primes_dvd
  · intro p h
    exact (Nat.prime_of_mem_primeFactors h).prime
  · intro p h
    have hp := Nat.prime_of_mem_primeFactors h
    have pb := bound p hp ((Nat.dvd_of_mem_primeFactors h).trans rv)
    exact Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩)

theorem unbounded_of_selectors (sel : ℕ → ℕ)
    (spec : ∀ i, 3 ≤ i → 1 < sel i ∧ Squarefree (sel i) ∧ sel i ∣ a i)
    (minimal : ∀ i, 3 ≤ i → ∀ v, 0 < v → sel i ∣ v → v < a i →
      ∃ j, 1 ≤ j ∧ j < i ∧ a j = v)
    (B : ℕ) : ∃ p, B < p ∧ p.Prime ∧ ∃ i, 0 < i ∧ p ∣ a i := by
  by_contra! allsmall
  obtain ⟨q,hq,pq⟩ := Nat.exists_infinite_primes (B+1)
  obtain ⟨N,hN⟩ := eventually_above (a:=a) (fun _ hi _ hj he => positive_inj hi hj he) (primorial B*q)
  let i := max 3 N
  have hi : 3 ≤ i := le_max_left .. 
  obtain ⟨hr,sq,rv⟩ := spec i hi
  have rb : sel i ≤ primorial B := factor_bound sq rv (by
    intro p pp pv
    by_contra! lt
    exact allsmall p lt pp i (by omega) pv)
  have lt : sel i*q < a i := lt_of_le_of_lt (Nat.mul_le_mul_right q rb) (hN i (le_max_right ..))
  obtain ⟨j,hj,_,eq⟩ := minimal i hi _ (Nat.mul_pos (by omega) pq.pos) (dvd_mul_right ..) lt
  exact allsmall q (by omega) pq j hj (eq ▸ dvd_mul_left q _)

theorem primes_appear_of_unbounded
    (unbounded : ∀ B : ℕ, ∃ p, B < p ∧ p.Prime ∧ ∃ i, 0 < i ∧ p ∣ a i)
    {p : ℕ} (hp : p.Prime) : ∃ j, 0 < j ∧ a j=p := by
  by_cases hp2 : p=2
  · exact ⟨2,by decide,hp2 ▸ (by decide +kernel : a 2=2)⟩
  obtain ⟨q,pq,hq,i,hi,div⟩ := unbounded p
  have qbig : 2 < q := lt_of_le_of_lt hp.two_le pq
  have eq : ∃ k, OccursFactor q k :=
    ⟨i,a i,in_history hi (by omega : i ≤ i+2),div⟩
  obtain ⟨_,prior⟩ := factor_first_spec pair_form step_value hq qbig eq
  obtain ⟨k,_,hk⟩ := prior p hp.pos pq
  have eh : ∃ k, OccursFactor p k := ⟨k,hk⟩
  have pos : 2 < p := by have := hp.two_le; omega
  exact ⟨_,by omega,(factor_first_spec pair_form step_value hp pos eh).1⟩
end Sycamore357994
namespace Sycamore357994
open OMA.S_oeis_a357994

theorem selected_output (i : ℕ) (hi : 3 ≤ i) :
    1 < sel i ∧ Squarefree (sel i) ∧ sel i ∣ a i :=
  ⟨(sel_spec hi).1,(sel_spec hi).2.1,sel_dvd hi⟩

theorem unbounded_prime_factor (B : ℕ) : ∃ p, B < p ∧ p.Prime ∧ ∃ i, 0 < i ∧ p ∣ a i :=
  unbounded_of_selectors sel selected_output sel_minimal B

theorem prime_occurs {p : ℕ} (hp : p.Prime) : ∃ j, 0 < j ∧ a j = p :=
  primes_appear_of_unbounded unbounded_prime_factor hp
end Sycamore357994

namespace Sycamore357994
open OMA.S_oeis_a357994 PrimePermutation.Introduction
open scoped Classical

private theorem two_event_of_fresh {q k : ℕ} (hq : q.Prime) (qt : 2 < q)
    (absent : ¬ OccursFactor q k) (seen : OccursFactor q (k+1)) :
    ∃ s ≥ k, nxt (seqList s) = firstNew 2 (seqList s) := by
  obtain ⟨x,y,l,L,hx⟩ := pair_form k
  have fresh : ∀ w ∈ x::y::l, ¬ q ∣ w := fun w hw hd => absent ⟨w,L ▸ hw,hd⟩
  have qx := fresh x (by simp)
  have hd : q ∣ nxt (x::y::l) := by
    obtain ⟨w,hw,dw⟩ := seen
    change w ∈ nxt (seqList k) :: seqList k at hw
    obtain eq|mem := List.mem_cons.mp hw
    · simpa only [eq,L] using dw
    · exact False.elim (absent ⟨w,mem,dw⟩)
  obtain ⟨r,hr,rx,sel⟩ := selector hx (y:=y) l
  by_cases r2 : r=2
  · exact ⟨k,le_rfl,by simpa [L,r2] using sel⟩
  obtain ⟨u,hu,eu,_,least⟩ := first_spec (by omega : 0<r) (x::y::l)
  have e := sel.trans eu
  have ⟨val,_⟩ := fresh_cofactor (r:=r) (by omega) hq (e ▸ dvd_mul_right r u)
    hd (e ▸ Nat.mul_pos (by omega) hu) (fun h => qx (h.trans rx)) fresh (by
      intro j hj hlt
      rw [e] at hlt
      exact least j hj ((Nat.mul_lt_mul_left (by omega : 0<r)).mp hlt))
  have list1 : seqList (k+1) = r*q::x::y::l := by simp [seqList,L,val]
  have list2 : seqList (k+2) = q::r*q::x::y::l := by
    change nxt (seqList (k+1)) :: seqList (k+1) = _
    rw [list1,next_prime hr rx hq qx (by intro h; exact fresh q (by simp [h]) (dvd_refl _))]
  have no : 2*q ∉ q::r*q::x::y::l := by
    intro h
    rcases List.mem_cons.mp h with h|h
    · omega
    rcases List.mem_cons.mp h with eq|mem
    · exact r2 ((Nat.mul_left_inj hq.ne_zero).mp eq).symm
    · exact fresh (2*q) mem (dvd_mul_left q 2)
  have list3 : seqList (k+3) = 2*q::q::r*q::x::y::l := by
    change nxt (seqList (k+2)) :: seqList (k+2) = _
    rw [list2,following_prime hq no]
  exact ⟨k+3,by omega,by rw [list3]; exact selects_two hq qt⟩

/-- Infinitely often, the generated term is the least unused even integer. -/
theorem even_events (unbounded : ∀ B : ℕ, ∃ p, B < p ∧ p.Prime ∧ ∃ i, 0 < i ∧ p ∣ a i)
    (N : ℕ) : ∃ s ≥ N, nxt (seqList s) = firstNew 2 (seqList s) := by
  let bound := (seqList N).toFinset.sup id
  obtain ⟨q,big,hq,i,hi,div⟩ := unbounded (max 2 bound)
  have qt : 2 < q := by omega
  have existsF : ∃ k, OccursFactor q k := ⟨i, a i, in_history hi (by omega),div⟩
  let t := Nat.find existsF
  have seen : OccursFactor q t := Nat.find_spec existsF
  have large : N < t := by
    by_contra! small
    obtain ⟨w,hw,dw⟩ := seen
    obtain ⟨j,hj,jb,eq⟩ := history_index hw
    have old := in_history (k:=N) hj (by omega : j ≤ N+2)
    have bm : w ≤ bound := by
      change id w ≤ (seqList N).toFinset.sup id
      apply Finset.le_sup
      exact List.mem_toFinset.mpr (eq ▸ old)
    have wp := eq ▸ pos_term hj
    have := Nat.le_of_dvd wp dw
    omega
  obtain ⟨k,ek⟩ : ∃ k, t=k+1 := ⟨t-1,by omega⟩
  have absent : ¬ OccursFactor q k := Nat.find_min existsF (by change k<t; omega)
  rw [ek] at seen
  obtain ⟨s,hs,ev⟩ := two_event_of_fresh hq qt absent seen
  exact ⟨s,by omega,ev⟩

theorem all_evens_of_unbounded
    (unbounded : ∀ B : ℕ, ∃ p, B < p ∧ p.Prime ∧ ∃ i, 0 < i ∧ p ∣ a i)
    {m : ℕ} (hm : 0 < m) (even : 2 ∣ m) : ∃ j, 1 ≤ j ∧ a j = m := by
  obtain ⟨N,after⟩ := PrimePermutation.Coverage.eventually_above
    (a:=a) (fun _ hi _ hj eq => positive_inj hi hj eq) m
  obtain ⟨s,hs,ev⟩ := even_events unbounded N
  have hlarge := after (s+3) (by omega)
  obtain ⟨u,hu,eq,_,least⟩ := first_spec (p:=2) (by decide) (seqList s)
  rw [step_value,ev,eq] at hlarge
  obtain ⟨v,rfl⟩ := even
  have mem := least v (by omega) (by omega)
  obtain ⟨j,hj,_,ej⟩ := history_index mem
  exact ⟨j,hj,ej⟩
end Sycamore357994

theorem OMA.solution : OMA.R_oeis_a357994_R1.H2 := by
  intro m hm hd
  exact Sycamore357994.all_evens_of_unbounded Sycamore357994.unbounded_prime_factor hm hd
