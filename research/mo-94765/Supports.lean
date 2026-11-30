import OMAReductions.R_mo_94765_R1

/-! Bounded separation by shifted decimal supports. Uses @AlfredMelson’s digit-sum lemmas; @thehalvo identified the obstruction for supports with the same differences. -/
namespace DecimalSupports
open OMA.S_mo_94765 OMA.R_mo_94765_R1 Finset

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

def value (S : Finset ℕ) : ℕ := ∑ i ∈ S, 10^i

def shift (S : Finset ℕ) (j : ℕ) : Finset ℕ := S.map (addRightEmbedding j)
where addRightEmbedding (j : ℕ) : ℕ ↪ ℕ := ⟨(· + j), fun _ _ h => Nat.add_right_cancel h⟩

private theorem shiftValue (S : Finset ℕ) (j : ℕ) :
    value (shift S j) = 10^j * value S := by
  simp only [value, shift, sum_map]
  change (∑ i ∈ S, 10^(i+j)) = _
  simp only [pow_add, mul_comm (10^j), sum_mul]

private theorem bound (S : Finset ℕ) (f : ℕ → ℕ) :
    digitSum (∑ i ∈ S, 10^i*f i) ≤ ∑ i ∈ S, f i := by
  induction S using Finset.induction_on with
  | empty => simp [digitSum]
  | @insert a s h ih =>
    simp only [sum_insert h]
    rw [add_comm (10^a*f a)]
    have hh := plusDigits (∑ i ∈ s, 10^i*f i) a (f a)
    omega

private theorem exactSum (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ i ∈ S, f i < 10) :
    digitSum (∑ i ∈ S, 10^i*f i) = ∑ i ∈ S, f i := by
  let g (i : ℕ) := if i ∈ S then f i else 0
  let k := S.sup id + 1
  have hk : S ⊆ range k := by
    intro i hi
    have h : i ≤ S.sup id := Finset.le_sup (f := id) hi
    exact mem_range.mpr (by dsimp [k]; omega)
  have hg (i : ℕ) : g i < 10 := by dsimp [g]; split <;> simp_all
  have h := (digitPoly g hg k).2
  have sub (u : ℕ → ℕ) : (∑ i ∈ range k, u i*g i) = ∑ i ∈ S, u i*f i := by
    calc
      _ = ∑ i ∈ S, u i*g i := (Finset.sum_subset hk (by intro i _ hi; simp [g,hi])).symm
      _ = _ := sum_congr rfl (by intro i hi; simp [g,hi])
  rw [sub (10^·)] at h
  simpa using h.trans (by simpa using sub (fun _ => 1))

private theorem collision (S : Finset ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i∈S) (hv : f i=10) :
    digitSum (∑ x ∈ S, 10^x*f x) < ∑ x ∈ S, f x := by
  rw [←Finset.sum_erase_add _ _ hi, ←Finset.sum_erase_add _ _ hi, hv, ←pow_succ]
  have h := plusPow (∑ x ∈ S.erase i, 10^x*f x) (i+1)
  have hh := bound (S.erase i) f
  omega

private def coeff (S T : Finset ℕ) (i : ℕ) :=
  (if i∈S then 9 else 0) + (if i∈T then 1 else 0)

private theorem weighted (S T : Finset ℕ) (u : ℕ → ℕ) :
    ∑ i ∈ S ∪ T, u i * coeff S T i = (∑ i ∈ S, u i)*9 + ∑ i ∈ T, u i := by
  have restrict (A : Finset ℕ) (c : ℕ) (h : A ⊆ S ∪ T) :
      (∑ i ∈ S ∪ T, u i * (if i∈A then c else 0)) = (∑ i ∈ A, u i)*c := by
    rw [sum_mul]
    calc
      _ = ∑ i ∈ A, u i * (if i∈A then c else 0) :=
        (sum_subset h (by intro i _ hi; simp [hi])).symm
      _ = _ := sum_congr rfl (by intro i hi; simp [hi])
  simp only [coeff, Nat.mul_add, sum_add_distrib]
  rw [restrict S 9 subset_union_left, restrict T 1 subset_union_right, mul_one]

theorem support_test (S : Finset ℕ) (j : ℕ) :
    digitSum ((10^j+9)*value S) = 10*S.card ↔ Disjoint S (shift S j) := by
  let T := shift S j
  have hv := weighted S T (10^·)
  change _ = value S*9+value T at hv
  rw [show value T = 10^j*value S from shiftValue _ _] at hv
  have hc := weighted S T (fun _ => 1)
  have hcard : T.card = S.card := card_map _
  simp only [one_mul, sum_const, Nat.nsmul_eq_mul, mul_one, hcard] at hc
  have hval : (10^j+9)*value S = ∑ i ∈ S ∪ T, 10^i*coeff S T i := by rw [hv]; ring
  rw [hval]
  change _ ↔ Disjoint S T
  constructor
  · intro he
    by_contra hn
    obtain ⟨i, hi, ht⟩ := Finset.not_disjoint_iff.mp hn
    have hh := collision (S∪T) (coeff S T) i (mem_union_left T hi) (by simp [coeff,hi,ht])
    omega
  · intro hd
    have hh := exactSum (S∪T) (coeff S T) (by
      intro i _
      have hn : i ∈ S → i ∉ T := fun hi => Finset.disjoint_left.mp hd hi
      dsimp [coeff]
      split_ifs <;> simp_all)
    omega

#print axioms support_test


theorem separates_by_shift (S T : Finset ℕ) (j : ℕ) (hc : S.card=T.card)
    (hd : Disjoint S (shift S j)) (hit : ¬ Disjoint T (shift T j))
    (hbound : 10^j+9 < value T) :
    ∃ n, 0 < n ∧ n < value T ∧ digitSum (n*value S) ≠ digitSum (n*value T) := by
  refine ⟨10^j+9, by positivity, hbound, ?_⟩
  rw [(support_test S j).mpr hd, hc]
  exact fun he => hit ((support_test T j).mp he.symm)

theorem shorter_binary (S T : Finset ℕ) (j k : ℕ) (hc : S.card=T.card)
    (hS : ∀ i ∈ S, i < j) (h0 : 0 ∈ T) (hj : j ∈ T)
    (hk : k ∈ T) (hk0 : 0 < k) (hkj : k < j) :
    ∃ n, 0 < n ∧ n < value T ∧ digitSum (n*value S) ≠ digitSum (n*value T) := by
  apply separates_by_shift S T j hc
  · apply Finset.disjoint_left.mpr
    intro i hi hshift
    obtain ⟨v, _, he⟩ := Finset.mem_map.mp hshift
    change v+j=i at he
    have := hS i hi
    omega
  · apply Finset.not_disjoint_iff.mpr
    refine ⟨j, hj, Finset.mem_map.mpr ⟨0,h0,?_⟩⟩
    change 0+j=j
    omega
  · have hsmall : 10 ≤ (10:ℕ)^k := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hk0
    have hh : ({k,j} : Finset ℕ) ⊆ T := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl <;> assumption
    have hl := Finset.sum_le_sum_of_subset_of_nonneg hh (f := fun i => (10:ℕ)^i)
      (by intros; exact Nat.zero_le _)
    simp [ne_of_lt hkj] at hl
    unfold value
    omega

#print axioms shorter_binary


private theorem digits_value (S : Finset ℕ) : digitSum (value S) = S.card := by
  simpa [value] using exactSum S (fun _ => 1) (by simp)

theorem all_unequal_lengths (S T : Finset ℕ) (j : ℕ) (hs0 : 0∈S) (ht0 : 0∈T)
    (hj : j∈T) (hS : ∀ i ∈ S, i<j) (hT : ∀ i ∈ T, i≤j) :
    ∃ n, 0 < n ∧ n < value T ∧ digitSum (n*value S) ≠ digitSum (n*value T) := by
  have hjpos := hS 0 hs0
  have hbig := single_le_sum (f := fun i => (10:ℕ)^i) (fun _ _ => Nat.zero_le _) hj
  change 10^j ≤ value T at hbig
  have hjten : 10 ≤ (10:ℕ)^j := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hjpos
  by_cases hc : S.card=T.card
  swap
  · exact ⟨1, by decide, by omega, by simpa only [one_mul,digits_value] using hc⟩
  by_cases hmid : ∃ k ∈ T, 0<k ∧ k<j
  · obtain ⟨k,hk,hpos,hlt⟩ := hmid
    exact shorter_binary S T j k hc hS ht0 hj hk hpos hlt
  have ends (i : ℕ) (hi : i∈T) : i=0 ∨ i=j := by
    have := hT i hi
    by_contra! hh
    exact hmid ⟨i,hi,by omega,by omega⟩
  have hcardT : 1 < T.card := Finset.one_lt_card.mpr ⟨0,ht0,j,hj,by omega⟩
  obtain ⟨s,hs,hsne⟩ := Finset.exists_mem_ne (show 1 < S.card by omega) 0
  have hsj := hS s hs
  have snot : ¬Disjoint S (shift S s) := Finset.not_disjoint_iff.mpr
    ⟨s,hs,Finset.mem_map.mpr ⟨0,hs0, by change 0+s=s; omega⟩⟩
  have tdis : Disjoint T (shift T s) := by
    apply Finset.disjoint_left.mpr
    intro i hi hshift
    obtain ⟨v,hv,he⟩ := Finset.mem_map.mp hshift
    change v+s=i at he
    rcases ends v hv with hv'|hv' <;> rcases ends i hi with hi'|hi' <;> omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (show s+1≤j by omega)
  rw [pow_succ] at hp
  have hs10 : 10 ≤ (10:ℕ)^s := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (show 1 ≤ s by omega)
  refine ⟨10^s+9, by positivity, by omega, ?_⟩
  rw [(support_test T s).mpr tdis, ← hc]
  exact fun he => snot ((support_test S s).mp he)

#print axioms all_unequal_lengths


/-- An equal-length counterexample with decimal digits zero or one would have
identical sets of distances between ones, even if their multiplicities differ. -/
theorem same_distances_of_no_separator (S T : Finset ℕ) (m : ℕ)
    (hS0 : 0∈S) (hT0 : 0∈T) (hmS : m∈S) (hmT : m∈T)
    (hs : ∀ i ∈ S, i ≤ m) (ht : ∀ i ∈ T, i ≤ m) (hm : 0 < m)
    (hbad : ∀ n, 0 < n → n < value T → digitSum (n*value S) = digitSum (n*value T))
    (j : ℕ) : (∃ x ∈ S, x+j ∈ S) ↔ (∃ x ∈ T, x+j ∈ T) := by
  have test (A : Finset ℕ) : (∃ x ∈ A, x+j ∈ A) ↔ ¬ Disjoint A (shift A j) := by
    rw [Finset.not_disjoint_iff]
    constructor
    · rintro ⟨x,hx,hy⟩
      exact ⟨x+j,hy,Finset.mem_map.mpr ⟨x,hx,rfl⟩⟩
    · rintro ⟨i,hi,hh⟩
      obtain ⟨x,hx,he⟩ := Finset.mem_map.mp hh
      change x+j=i at he
      exact ⟨x,hx,he.symm ▸ hi⟩
  rcases lt_trichotomy j m with hj|hj|hj
  · have v := single_le_sum (f := fun i => (10:ℕ)^i) (fun _ _ => Nat.zero_le _) hmT
    change 10^m ≤ value T at v
    have ten : 10 ≤ (10:ℕ)^m := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hm
    have card := hbad 1 (by decide) (by omega)
    simp only [one_mul,digits_value] at card
    by_cases j0 : j=0
    · subst j
      exact iff_of_true ⟨0,hS0,hS0⟩ ⟨0,hT0,hT0⟩
    have small := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (show j+1 ≤ m by omega)
    rw [pow_succ] at small
    have ten' : 10 ≤ (10:ℕ)^j := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (show 1 ≤ j by omega)
    have he := hbad (10^j+9) (by positivity) (by omega)
    rw [test S, test T, ← support_test, ← support_test, he, card]
  · subst j
    exact iff_of_true ⟨0,hS0,by simpa using hmS⟩ ⟨0,hT0,by simpa using hmT⟩
  · have nohit (A : Finset ℕ) (hA : ∀ i ∈ A, i ≤ m) : ¬∃ x ∈ A, x+j ∈ A := by
      rintro ⟨x,_,hi⟩
      have := hA _ hi
      omega
    exact iff_of_false (nohit S hs) (nohit T ht)

#print axioms same_distances_of_no_separator

def triple (S : Finset ℕ) (u v : ℕ) : Prop := ∃ z∈S, z+u∈S ∧ z+u+v∈S

theorem triple_test (S : Finset ℕ) (u v : ℕ) :
    digitSum ((10^(u+v)+10^v+8)*value S) = 10*S.card ↔ ¬triple S u v := by
  let B := shift S v
  let C := shift S (u+v)
  let U := S ∪ B ∪ C
  let f (i : ℕ) := (if i∈S then 8 else 0)+(if i∈B then 1 else 0)+(if i∈C then 1 else 0)
  have sw (w : ℕ → ℕ) : ∑ i ∈ U, w i*f i =
      (∑ i ∈ S, w i)*8+(∑ i ∈ B, w i)+(∑ i ∈ C, w i) := by
    have restrict (A : Finset ℕ) (c : ℕ) (h : A ⊆ U) :
        (∑ i ∈ U, w i*(if i∈A then c else 0)) = (∑ i ∈ A, w i)*c := by
      rw [sum_mul]
      calc
        _ = ∑ i ∈ A, w i*(if i∈A then c else 0) := (sum_subset h (by intro i _ hi; simp [hi])).symm
        _ = _ := sum_congr rfl (by intro i hi; simp [hi])
    simp only [f, Nat.mul_add, sum_add_distrib]
    rw [restrict S 8 (subset_trans subset_union_left subset_union_left),
        restrict B 1 (subset_trans subset_union_right subset_union_left),
        restrict C 1 subset_union_right, mul_one, mul_one]
  have hv := sw (10^·)
  change _ = value S*8+value B+value C at hv
  rw [show value B = _ from shiftValue S v, show value C = _ from shiftValue S (u+v)] at hv
  have hc := sw (fun _ => 1)
  have cb : B.card = S.card := card_map _
  have cc : C.card = S.card := card_map _
  simp only [one_mul, sum_const, Nat.nsmul_eq_mul, mul_one, cb, cc] at hc
  have val : (10^(u+v)+10^v+8)*value S = ∑ i ∈ U, 10^i*f i := by rw [hv]; ring
  rw [val]
  constructor
  · intro he ⟨z,hz,hu,hv'⟩
    let i := z+u+v
    have ib : i∈B := mem_map.mpr ⟨z+u,hu,rfl⟩
    have ic : i∈C := mem_map.mpr ⟨z,hz,by change z+(u+v)=z+u+v; omega⟩
    have iS : i∈S := hv'
    have iU : i∈U := mem_union_right _ ic
    have h := collision U f i iU (by simp [f,ib,ic,iS])
    omega
  · intro h
    have hf (i : ℕ) (_ : i∈U) : f i < 10 := by
      have n : i∈S → i∈B → i∈C → False := by
        intro hi hb hc'
        obtain ⟨x,hx,hxi⟩ := mem_map.mp hb
        obtain ⟨z,hz,hzi⟩ := mem_map.mp hc'
        change x+v=i at hxi
        change z+(u+v)=i at hzi
        exact h ⟨z,hz,(show x=z+u by omega) ▸ hx,(show i=z+u+v by omega) ▸ hi⟩
      dsimp [f]
      split_ifs <;> simp_all
    have hh := exactSum U f hf
    omega

def four (a b m : ℕ) : Finset ℕ := {0,a,b,m}

private theorem four_pattern (a b m u v : ℕ) (ha : 0 < a) (hb : a < b) (hm : b < m)
    (hu : 0 < u) (hv : 0 < v) (hw : u+v < m) :
    triple (four a b m) u v ↔ (u=a ∧ u+v=b) ∨ (a+u=b ∧ b+v=m) := by
  simp only [triple, four, mem_insert, mem_singleton]
  constructor
  · rintro ⟨z,hz,hzu,hzuv⟩
    omega
  · rintro (h|h)
    · exact ⟨0,by omega⟩
    · exact ⟨a,by omega⟩

private theorem four_card (a b m : ℕ) (ha : 0 < a) (hb : a < b) (hm : b < m) :
    (four a b m).card = 4 := by
  simp [four, ne_of_lt ha, ne_of_lt (show 0 < b by omega), ne_of_lt (show 0 < m by omega),
    ne_of_lt hb, ne_of_lt hm, ne_of_lt (show a < m by omega)]

theorem four_ones (a b c d m : ℕ) (ha : 0 < a) (hb : a < b) (hm : b < m)
    (hc : 0 < c) (hd : c < d) (hm' : d < m) (hne : a≠c ∨ b≠d) :
    ∃ n, 0 < n ∧ n < value (four c d m) ∧
    digitSum (n*value (four a b m)) ≠ digitSum (n*value (four c d m)) := by
  by_contra! bad
  have htop := single_le_sum (f := fun i => (10:ℕ)^i) (fun _ _ => Nat.zero_le _)
    (show m∈four c d m by simp [four])
  change 10^m ≤ value (four c d m) at htop
  have transfer (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (hw : u+v < m) :
      ((u=a ∧ u+v=b) ∨ (a+u=b ∧ b+v=m)) →
      ((u=c ∧ u+v=d) ∨ (c+u=d ∧ d+v=m)) := by
    have hlow := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (show v ≤ u+v by omega)
    have hhigh := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (show u+v+1 ≤ m by omega)
    rw [pow_succ] at hhigh
    have hten : 10 ≤ (10:ℕ)^(u+v) := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (show 1 ≤ u+v by omega)
    have he := bad (10^(u+v)+10^v+8) (by positivity) (by omega)
    have ht := triple_test (four a b m) u v
    have ht' := triple_test (four c d m) u v
    rw [four_card _ _ _ ha hb hm, he] at ht
    rw [four_card _ _ _ hc hd hm'] at ht'
    rw [four_pattern _ _ _ _ _ ha hb hm hu hv hw] at ht
    rw [four_pattern _ _ _ _ _ hc hd hm' hu hv hw] at ht'
    intro hx
    by_contra hn
    exact (ht.mp (ht'.mpr hn)) hx
  have h1 := transfer a (b-a) ha (by omega) (by omega) (by omega)
  have h2 := transfer (b-a) (m-b) (by omega) (by omega) (by omega) (by omega)
  omega

#print axioms triple_test
#print axioms four_ones
end DecimalSupports
