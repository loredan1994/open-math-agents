import History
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
#print axioms Sycamore357994.sel_spec
#print axioms Sycamore357994.sel_dvd
#print axioms Sycamore357994.sel_minimal
