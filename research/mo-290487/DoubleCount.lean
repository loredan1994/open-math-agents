import MarkedCriterion
namespace Vincular

theorem sum_mark_fibers {α M : Type*} [DecidableEq M] [Fintype M]
    (A : Finset α) (marks : α → Finset M) (j : ℕ) :
    (∑ x ∈ A, (marks x).card.choose j) =
    ∑ E ∈ (Finset.univ : Finset M).powersetCard j, (A.filter fun x => E ⊆ marks x).card := by
  classical
  let P := (Finset.univ : Finset M).powersetCard j
  have row (x : α) : (marks x).card.choose j =
      ∑ E ∈ P, if E ⊆ marks x then 1 else 0 := by
    rw [Finset.sum_boole]
    have same : P.filter (fun E => E ⊆ marks x) = (marks x).powersetCard j := by
      ext E
      simp [P,Finset.mem_powersetCard,and_comm]
    rw [same,Finset.card_powersetCard]; simp
  simp_rw [row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro E _
  rw [Finset.sum_boole]; simp

/-- Regroup the left count as coefficients of each possible number of marks.
The predicate can fix anchor, first letter and record count simultaneously. -/
theorem regroup_by_card {α : Type*} (A : Finset α) (t : α → ℕ) (n j : ℕ)
    (hb : ∀ x∈A, t x ≤ n) :
    (∑ k ∈ Finset.range (n+1), (A.filter fun x => t x=k).card * k.choose j) =
    ∑ x ∈ A, (t x).choose j := by
  classical
  have row (k : ℕ) : (A.filter fun x => t x=k).card * k.choose j =
      ∑ x ∈ A, if t x=k then k.choose j else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  have ht : t x ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (hb x hx))
  simpa [ht, eq_comm] using
    (Finset.sum_ite_eq' (Finset.range (n+1)) (t x) (fun k => k.choose j))

theorem compare_marked {α β M : Type*} [DecidableEq M] [Fintype M]
    (A : Finset α) (B : Finset β) (L : α → Finset M) (R : β → Finset M)
    (e : Equiv.Perm M) (j : ℕ)
    (h : ∀ E : Finset M, E.card = j →
      (A.filter fun x => E ⊆ L x).card = (B.filter fun y => E.map e.toEmbedding ⊆ R y).card) :
    (∑ x ∈ A, (L x).card.choose j) = ∑ y ∈ B, (R y).card.choose j := by
  classical
  rw [sum_mark_fibers, sum_mark_fibers]
  calc
    _ = ∑ E ∈ (Finset.univ : Finset M).powersetCard j, (B.filter fun y => E.map e.toEmbedding ⊆ R y).card := by
      apply Finset.sum_congr rfl
      intro E hE
      exact h E (Finset.mem_powersetCard.mp hE).2
    _ = _ := by
      conv_rhs => rw [← Finset.map_univ_equiv e, Finset.powersetCard_map, Finset.sum_map]
      rfl

#print axioms compare_marked
#print axioms sum_mark_fibers
#print axioms regroup_by_card
end Vincular
