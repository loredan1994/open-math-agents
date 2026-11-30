import Least
namespace Sycamore357994
open OMA.S_oeis_a357994

theorem step_value (k : ℕ) : a (k+3) = nxt (seqList k) := by
  simp [a,seqList,show k+3-2 = k+1 by omega]

theorem pair_form (k : ℕ) : ∃ x y l, seqList k = x::y::l ∧ 1<x := by
  induction k with
  | zero => exact ⟨2,1,[],rfl,by decide⟩
  | succ k ih =>
    obtain ⟨x,y,l,h,hx⟩ := ih
    obtain ⟨r,hr,_,he⟩ := selector hx (y:=y) l
    obtain ⟨b,hb,hv,_⟩ := first_spec (by omega : 0 < r) (x::y::l)
    refine ⟨nxt (seqList k),x,y::l,by simp [seqList,h],?_⟩
    rw [h,he,hv]
    exact lt_of_lt_of_le hr (Nat.le_mul_of_pos_right _ hb)

theorem new_outside (k : ℕ) : nxt (seqList k) ∉ seqList k := by
  obtain ⟨x,y,l,eq,hx⟩ := pair_form k
  obtain ⟨r,hr,_,he⟩ := selector hx (y:=y) l
  obtain ⟨b,_,hv,hm,_⟩ := first_spec (by omega : 0 < r) (x::y::l)
  rwa [eq,he,hv]

theorem history_eq (k : ℕ) : seqList k = ((List.range (k+2)).map (fun i => a (i+1))).reverse := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k+1+2 = (k+2)+1 by omega,List.range_succ,List.map_append,List.reverse_append]
    simp [seqList,ih.symm,step_value]

theorem in_history {k i : ℕ} (hi : 1 ≤ i) (hb : i ≤ k+2) : a i ∈ seqList k := by
  rw [history_eq,List.mem_reverse,List.mem_map]
  exact ⟨i-1,List.mem_range.mpr (by omega),by rw [Nat.sub_add_cancel hi]⟩

theorem history_index {k v : ℕ} (h : v ∈ seqList k) : ∃ i, 1 ≤ i ∧ i ≤ k+2 ∧ a i = v := by
  rw [history_eq,List.mem_reverse,List.mem_map] at h
  obtain ⟨i,hi,eq⟩ := h
  have := List.mem_range.mp hi
  exact ⟨i+1,by omega,by omega,eq⟩

theorem pos_term {i : ℕ} (hi : 0 < i) : 0 < a i := by
  by_cases he : i=1
  · simp [he,a]
  obtain ⟨x,y,l,eq,hx⟩ := pair_form (i-2)
  simpa [a,he,hi.ne',eq] using (show 0 < x by omega)

theorem earlier_ne {i j : ℕ} (hi : 0 < i) (lt : i < j) : a i ≠ a j := by
  by_cases h : j ≤ 2
  · obtain rfl : i=1 := by omega
    obtain rfl : j=2 := by omega
    decide
  have hm := in_history (k:=j-3) hi (by omega : i ≤ j-3+2)
  have he : a j = nxt (seqList (j-3)) := by
    simpa [Nat.sub_add_cancel (show 3 ≤ j by omega)] using step_value (j-3)
  intro eq
  rw [eq,he] at hm
  exact new_outside (j-3) hm

theorem positive_inj {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (h : a i = a j) : i=j := by
  rcases lt_trichotomy i j with lt|eq|lt
  · exact False.elim (earlier_ne hi lt h)
  · exact eq
  · exact False.elim (earlier_ne hj lt h.symm)
end Sycamore357994
#print axioms Sycamore357994.positive_inj
