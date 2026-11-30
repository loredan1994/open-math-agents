import Introduction
import History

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
#print axioms Sycamore357994.ordered_of_injective

#print axioms Sycamore357994.prime_order
