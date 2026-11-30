import Order
import Coverage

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
#print axioms Sycamore357994.even_events
#print axioms Sycamore357994.all_evens_of_unbounded
