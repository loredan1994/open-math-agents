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


theorem digits_value (S : Finset ℕ) : digitSum (value S) = S.card := by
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

/-- A decimal probe with positive weights totalling ten detects simultaneous
overlap of all the shifted supports. -/
theorem template_test (S K : Finset ℕ) (w : ℕ → ℕ) (hw : ∀ k∈K, 0 < w k)
    (hten : ∑ k ∈ K, w k = 10) :
    digitSum ((∑ k ∈ K, 10^k*w k)*value S) = 10*S.card ↔
      ¬∃ i : ℕ, ∀ k∈K, i∈shift S k := by
  let U := K.biUnion (shift S)
  let f (i : ℕ) := ∑ k ∈ K, if i∈shift S k then w k else 0
  have weightedTemplate (g : ℕ → ℕ) :
      ∑ i ∈ U, g i * f i = ∑ k ∈ K, (∑ i ∈ shift S k, g i)*w k := by
    simp only [f, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [sum_mul]
    have sub : shift S k ⊆ U := Finset.subset_biUnion_of_mem (shift S) hk
    calc
      _ = ∑ i ∈ shift S k, g i * (if i∈shift S k then w k else 0) :=
        (sum_subset sub (by intro i _ hi; simp [hi])).symm
      _ = _ := sum_congr rfl (by intro i hi; simp [hi])
  have val : (∑ k ∈ K, 10^k*w k)*value S = ∑ i ∈ U, 10^i*f i := by
    rw [weightedTemplate, sum_mul]
    apply sum_congr rfl
    intro k _
    change _ = value (shift S k)*w k
    rw [shiftValue]; ring
  have mass : ∑ i ∈ U, f i = 10*S.card := by
    have h := weightedTemplate (fun _ => 1)
    simpa [shift,←Finset.mul_sum,hten,mul_comm 10] using h
  rw [val,←mass]
  constructor
  · rintro he ⟨i,hi⟩
    obtain ⟨k,hk⟩ : K.Nonempty := by
      by_contra! h
      simp [h] at hten
    have here : i∈U := mem_biUnion.mpr ⟨k,hk,hi k hk⟩
    have hit : f i=10 := by
      rw [←hten]
      exact sum_congr rfl (by intro k hk; simp [hi k hk])
    exact (collision U f i here hit).ne he
  · intro miss
    apply exactSum
    intro i _
    obtain ⟨k,hk,hn⟩ : ∃ k∈K, i∉shift S k := by
      by_contra! h
      exact miss ⟨i,h⟩
    rw [←hten]
    apply Finset.sum_lt_sum
    · intro j hj
      split <;> omega
    · exact ⟨k,hk, by simpa [hn] using hw k hk⟩

#print axioms template_test
end DecimalSupports


namespace DecimalSupports
open Finset

private theorem range_value_lt (n : ℕ) : value (range n)  <  10^n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    simp only [value, sum_range_succ,pow_succ] at *
    have hpos : 0  <  (10 : ℕ)^n := by positivity
    omega

/-- After the common leading digit is removed, the highest remaining occupied
position of the larger value bounds every remaining position in either word. -/
theorem tallest_internal {S T : Finset ℕ} {m : ℕ} (hm : 0 < m) (h0 : 0 ∈ T)
    (hSm : m ∈ S) (hTm : m ∈ T) (hTmax : ∀ i ∈ T, i ≤ m) (hlt : value S < value T) :
    ∃ s ∈ T, s < m ∧ ∀ i ∈ S ∪ T, i ≠ m → i ≤ s := by
  have hn : (T.erase m).Nonempty := ⟨0,mem_erase.mpr ⟨by omega,h0⟩⟩
  let s := (T.erase m).max' hn
  have hs : s ∈ T.erase m := max'_mem _ hn
  obtain ⟨hne,hsT⟩ := mem_erase.mp hs
  have boundT (i : ℕ) (hi : i ∈ T.erase m) : i ≤ s := le_max' _ _ hi
  have rest : value (S.erase m)  <  value (T.erase m) := by
    unfold value at hlt ⊢
    rw [←sum_erase_add _ _ hSm,←sum_erase_add _ _ hTm] at hlt
    omega
  have boundV : value (T.erase m) < 10^(s+1) := by
    apply lt_of_le_of_lt _ (range_value_lt (s+1))
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi;exact mem_range.mpr (Nat.lt_succ_of_le (boundT i hi))
    · intro _ _ _;exact Nat.zero_le _
  refine ⟨s,hsT,lt_of_le_of_ne (hTmax s hsT) hne,?_⟩
  intro i hi him
  rcases mem_union.mp hi with hS|hT
  · by_contra! gt
    have pow : 10^(s+1)  ≤  (10:ℕ)^i := Nat.pow_le_pow_right (by decide) gt
    have mem : i ∈ S.erase m := mem_erase.mpr ⟨him,hS⟩
    have le : (10:ℕ)^i  ≤  value (S.erase m) :=
      single_le_sum (f:=fun j => (10:ℕ)^j) (fun _ _ => Nat.zero_le _) mem
    omega
  · exact boundT i (mem_erase.mpr ⟨him,hT⟩)

#print axioms tallest_internal
end DecimalSupports


namespace DecimalSupports
open OMA.S_mo_94765 Finset

theorem binary_equal_length_core (S T : Finset ℕ) (m s : ℕ) (hm : 0 < m)
    (hS0 : 0∈S) (hT0 : 0∈T) (hSm : m∈S) (hTm : m∈T)
    (hsS : ∀ i∈S, i≠m → i ≤ s) (hsT : ∀ i∈T, i≠m → i ≤ s)
    (hs : s∈T) (hsm : s < m) (hlt : value S < value T) :
    ∃ n, 0 < n ∧ n < value T ∧ digitSum (n*value S) ≠ digitSum (n*value T) := by
  by_contra! bad
  have hsub : ({m,s} : Finset ℕ) ⊆ T := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> assumption
  have lower := sum_le_sum_of_subset_of_nonneg hsub (f := fun i => (10:ℕ)^i) (by intros; exact Nat.zero_le _)
  simp [ne_of_gt hsm] at lower
  change 10^m+10^s ≤ value T at lower
  have hmten : 10 ≤ (10:ℕ)^m := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hm
  have digits (A : Finset ℕ) : digitSum (value A) = A.card := by
    exact digits_value A
  have spos : 0 < (10:ℕ)^s := pow_pos (by decide) _
  have hcard := bad 1 (by decide) (by omega)
  simp only [one_mul,digits] at hcard
  have mS (i : ℕ) (h : i∈S) : i ≤ m := by by_cases i=m <;> first | omega | have := hsS i h (by assumption); omega
  have mT (i : ℕ) (h : i∈T) : i ≤ m := by by_cases i=m <;> first | omega | have := hsT i h (by assumption); omega
  have agree (i : ℕ) (hexc : i ≠ m-s) : i∈S ↔ i∈T := by
    by_cases hi : i=0
    · subst i; exact iff_of_true hS0 hT0
    by_cases top : i=m
    · subst i; exact iff_of_true hSm hTm
    by_cases overshoot : m < i
    · exact iff_of_false (fun h => (by have := mS i h; omega)) (fun h => (by have := mT i h; omega))
    let v := m-i
    have hv : 0 < v := by dsimp [v]; omega
    have hiv : i+v=m := by dsimp [v]; omega
    by_cases small : v < s
    · have hl := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (show v+1 ≤ s by omega)
      rw [pow_succ] at hl
      have hten : 10 ≤ (10:ℕ)^v := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hv
      have he := bad (10^(i+v)+10^v+8) (by positivity) (by rw [hiv]; omega)
      have hs1 := triple_test S i v
      have ht1 := triple_test T i v
      rw [he,hcard] at hs1
      have full (A : Finset ℕ) (h0 : 0∈A) (hm' : m∈A) (bnd : ∀ x∈A, x ≤ m) :
          triple A i v ↔ i∈A := by
        constructor
        · rintro ⟨z,hz,hzi,hziv⟩
          have h := bnd _ hziv
          have : z=0 := by omega
          simpa [this] using hzi
        · intro h
          exact ⟨0,h0,by simpa using h,by simpa [hiv] using hm'⟩
      rw [full S hS0 hSm mS] at hs1
      rw [full T hT0 hTm mT] at ht1
      exact not_iff_not.mp (hs1.symm.trans ht1)
    · have large : s < v := by dsimp [v] at *; omega
      have far (A : Finset ℕ) (hm' : m∈A) (bnd : ∀ z∈A, z≠m → z ≤ s) :
          (∃ x ∈ A, x+v∈A) ↔ i∈A := by
        constructor
        · rintro ⟨z,hz,hzv⟩
          have hend : z+v=m := by by_contra! h; have := bnd _ hzv h; omega
          have : z=i := by omega
          simpa [this] using hz
        · exact fun h => ⟨i,h,hiv.symm ▸ hm'⟩
      have same := same_distances_of_no_separator S T m hS0 hT0 hSm hTm mS mT hm bad v
      simpa only [far S hSm hsS,far T hTm hsT] using same
  have eq : S = T := by
    by_cases ht : m-s ∈ T
    · apply Finset.eq_of_subset_of_card_le _ hcard.ge
      intro i hi
      by_cases he : i=m-s
      · simpa [he] using ht
      · exact (agree i he).mp hi
    · symm
      apply Finset.eq_of_subset_of_card_le _ hcard.le
      intro i hi
      have he : i≠m-s := fun h => ht (h ▸ hi)
      exact (agree i he).mpr hi
  rw [eq] at hlt
  omega

#print axioms binary_equal_length_core
end DecimalSupports

namespace DecimalSupports
open OMA.S_mo_94765 Finset

/-- The bounded decimal digit-sum conjecture for all positive integers with
only zero and one digits whose last digit is one. -/
theorem binary_root (S T : Finset ℕ) (hS : 0∈S) (hT : 0∈T) (hlt : value S < value T) :
    ∃ n, 0 < n ∧ n < value T ∧ digitSum (n*value S) ≠ digitSum (n*value T) := by
  let s := S.max' ⟨0,hS⟩
  let t := T.max' ⟨0,hT⟩
  have ms : s∈S := max'_mem _ _
  have mt : t∈T := max'_mem _ _
  have bs (i : ℕ) (hi : i∈S) : i ≤ s := le_max' _ _ hi
  have bt (i : ℕ) (hi : i∈T) : i ≤ t := le_max' _ _ hi
  rcases lt_trichotomy s t with hs | same | ht
  · exact all_unequal_lengths S T t hS hT mt (by intro i hi; have := bs i hi; omega) bt
  · have mst : t∈S := same ▸ ms
    by_cases z : t=0
    · have eq : S=T := by
        ext i
        constructor
        · intro hi; have := bs i hi; have : i=0 := by omega
          simpa [this] using hT
        · intro hi; have := bt i hi; have : i=0 := by omega
          simpa [this] using hS
      exact False.elim ((ne_of_lt hlt) (congrArg value eq))
    have pos : 0 < t := by omega
    obtain ⟨k,hk,hkt,hbound⟩ := tallest_internal pos hT mst mt bt hlt
    exact binary_equal_length_core S T t k pos hS hT mst mt
      (fun i hi => hbound i (mem_union_left _ hi))
      (fun i hi => hbound i (mem_union_right _ hi)) hk hkt hlt
  · obtain ⟨n,hn,hnlt,hne⟩ := all_unequal_lengths T S s hT hS ms
      (by intro i hi; have := bt i hi; omega) bs
    exact ⟨n,hn,lt_trans hnlt hlt,Ne.symm hne⟩

#print axioms binary_root
end DecimalSupports
