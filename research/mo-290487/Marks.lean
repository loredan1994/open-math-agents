import Mathlib
namespace Vincular
/-- Mark positions are zero-based. At first value a+1, reverse the first a
edges onto the top a positions and shift the remaining edges down. -/
def markRelabel (N a : ℕ) (ha : a ≤ N) : Equiv.Perm (Fin N) where
  toFun i := ⟨if i.val<a then N-1-i.val else i.val-a, by have := i.isLt; split <;> omega⟩
  invFun j := ⟨if j.val<N-a then j.val+a else N-1-j.val, by have := j.isLt; split <;> omega⟩
  left_inv i := by apply Fin.ext; have := i.isLt; dsimp only; split_ifs <;> omega
  right_inv j := by apply Fin.ext; have := j.isLt; dsimp only; split_ifs <;> omega

theorem marked_prefix {N a} (ha : a ≤ N) (E : Finset (Fin N)) :
    ((E.map (markRelabel N a ha).toEmbedding).filter (fun j => N-a ≤ j.val)).card =
    (E.filter (fun i => i.val < a)).card := by
  rw [Finset.filter_map]
  simp only [Finset.card_map, Equiv.coe_toEmbedding]
  congr 1
  apply Finset.filter_congr
  intro i hi
  have := i.isLt
  change (N-a ≤ (if i.val < a then N-1-i.val else i.val-a)) ↔ _
  split_ifs <;> omega

/-- Boundary between the two relabeled intervals gives precisely the
forbidden marked edge immediately preceding the first letter. -/
theorem mark_forbidden {N a} (ha : a ≤ N) (i : Fin N) :
    (markRelabel N a ha i).val = N-a ↔ i.val+1 = a := by
  change (if i.val<a then N-1-i.val else i.val-a) = N-a ↔ _
  have := i.isLt
  split_ifs <;> omega

theorem mark_forbidden_first {N a} (ha : a ≤ N) (hab : a < N) (i : Fin N) :
    (markRelabel N a ha i).val = 0 ↔ i.val = a := by
  change (if i.val<a then N-1-i.val else i.val-a) = 0 ↔ _
  have := i.isLt
  split_ifs <;> omega

theorem mark_forbidden_second {N a b} (hb : b ≤ N) (hab : a < b) (i : Fin N) :
    (markRelabel N a (by omega) i).val = b-a-1 ↔ i.val+1 = b := by
  change (if i.val<a then N-1-i.val else i.val-a) = b-a-1 ↔ _
  have := i.isLt
  split_ifs <;> omega
end Vincular
