import OMAStatements.S_oeis_a378233
namespace PrimeGap378233
open OMA.S_oeis_a378233

@[simp] theorem terms_length (k : ℕ) : (terms k).length = k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms,ih,Nat.add_assoc]

private theorem old_lookup {k i : ℕ} (hi : i<k+2) :
    (terms (k+1)).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  simp only [terms,List.reverse_cons,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using hi)]

@[simp] theorem a_one : a 1 = 1 := rfl
@[simp] theorem a_two : a 2 = 2 := rfl

theorem step_value (k : ℕ) : a (k+3) = OMA.S_oeis_a378233.next (terms k) := by
  unfold a
  rw [old_lookup (k:=k+2) (by omega),old_lookup (k:=k+1) (by omega)]
  simp only [terms,List.reverse_cons,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem history_eq (k : ℕ) : terms k = ((List.range (k+2)).map fun i => a (i+1)).reverse := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k+1+2 = (k+2)+1 by omega,List.range_succ,List.map_append,List.reverse_append]
    simp [terms,ih.symm,step_value]

theorem in_history {k i : ℕ} (hi : 1 ≤ i) (hb : i ≤ k+2) : a i ∈ terms k := by
  rw [history_eq,List.mem_reverse,List.mem_map]
  exact ⟨i-1,List.mem_range.mpr (by omega),by rw [Nat.sub_add_cancel hi]⟩

theorem history_index {k v : ℕ} (h : v ∈ terms k) : ∃ i, 1 ≤ i ∧ i ≤ k+2 ∧ a i = v := by
  rw [history_eq,List.mem_reverse,List.mem_map] at h
  obtain ⟨i,hi,eq⟩ := h
  have := List.mem_range.mp hi
  exact ⟨i+1,by omega,by omega,eq⟩

theorem first_pair (k : ℕ) : (terms k).getD 0 0 = a (k+2) ∧ (terms k).getD 1 0 = a (k+1) := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => exact ⟨(step_value k).symm,ih.1⟩

end PrimeGap378233
#print axioms PrimeGap378233.history_eq
