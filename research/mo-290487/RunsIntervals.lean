import RunsStats

namespace Vincular.Runs
open OMA.S_mo_290487

theorem expand_append (E : List ℕ) (u v : Word) : expand E (u++v)=expand E u++expand E v := by
  induction E with
  | nil => rfl
  | cons x es ih => simp only [expand,ih,insertNext,List.flatMap_append]

theorem expand_nil (E : List ℕ) : expand E []=[] := by
  induction E with
  | nil => rfl
  | cons x es ih => simp [expand,ih,insertNext]

theorem expand_heads (E : List ℕ) (u : Word) :
    expand E u=u.flatMap (fun a => expand E [a]) := by
  induction u with
  | nil => exact expand_nil _
  | cons a u ih =>
    exact (expand_append E [a] u).trans (by rw [ih]; rfl)

private theorem range_mem {a k i : ℕ} : i∈List.range' a k ↔ a ≤ i ∧ i<a+k := by
  simp only [List.mem_range',one_mul]
  constructor
  · rintro ⟨j,h,rfl⟩; omega
  · rintro ⟨_,_⟩; exact ⟨i-a,by omega,by omega⟩

/-- Starting from any letter, expansion continues exactly as long as its
outgoing edge is marked. For a surviving head its incoming edge is unmarked
as well, by contract_mem. Here m denotes the number of marked edges in the run. -/
theorem maximal_interval {E : List ℕ} (desc : E.Pairwise (·>·)) (a : ℕ) :
    ∃ m, expand E [a] = List.range' a (m+1) ∧
      (∀ j, a ≤ j → j < a+m → j∈E) ∧ a+m∉E := by
  induction E with
  | nil => exact ⟨0,by simp [expand,List.range'_succ],by simp,by simp⟩
  | cons x es ih =>
    obtain ⟨hx,hes⟩ := List.pairwise_cons.mp desc
    obtain ⟨m,hm,inter,last⟩ := ih hes
    by_cases eq : a+m=x
    · refine ⟨m+1,?_,?_,?_⟩
      · rw [expand,hm,List.range'_1_concat,insertNext,List.flatMap_append]
        rw [show List.flatMap (grow x) (List.range' a m) = List.range' a m from
          insert_eq (x:=x) (by rw [range_mem]; omega)]
        rw [List.range'_1_concat,List.range'_1_concat]
        simp [eq,grow,List.append_assoc]; omega
      · intro j lo hi
        by_cases ex : j=x
        · simp [ex]
        · exact List.mem_cons_of_mem _ (inter j lo (by omega))
      · simp only [List.mem_cons,not_or]
        refine ⟨by omega,fun h => ?_⟩
        have := hx _ h; omega
    · have outside : x∉List.range' a (m+1) := by
        rw [range_mem]; rintro ⟨lo,hi⟩
        have := hx _ (inter x lo (by omega)); omega
      refine ⟨m,?_,?_,?_⟩
      · rw [expand,hm,insert_eq outside]
      · intro j lo hi; exact List.mem_cons_of_mem _ (inter j lo hi)
      · simp [eq,last]

/-- All letters below a threshold in the canonical alphabet 1,...,N+1. -/
theorem alphabet_rank (N a : ℕ) :
    ((alphabet N).filter (·<a)).length=min (N+1) (a-1) := by
  induction N with
  | zero =>
    by_cases h : 1<a <;> simp [alphabet,List.range'_succ,h] <;> omega
  | succ N ih =>
    change ((List.range' 1 (N+1+1)).filter _).length=_
    rw [List.range'_1_concat,List.filter_append,List.length_append]
    change ((alphabet N).filter _).length + _ = _
    rw [ih]
    by_cases h : 1 + (N+1) < a <;> simp [h] <;> omega

private theorem count_edges {N : ℕ} (E : Finset (Fin N)) (p : ℕ → Prop) [DecidablePred p] :
    (edges E).countP (fun e => decide (p e))=(E.filter fun e => p (e.val+1)).card := by
  have nd : (edges E).Nodup := (E.map (edgeVal N)).sort_nodup (·≥·)
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (nd.filter _)]
  rw [List.toFinset_filter]
  have same : (edges E).toFinset = E.map (edgeVal N) := by ext; simp [edges]
  rw [same,Finset.filter_map,Finset.card_map]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro e he
  simp [edgeVal]; rfl

/-- The number of surviving heads below a first value equals its original
rank minus the number of contracted marked successors below it. -/
theorem canonical_rank {N : ℕ} (E : Finset (Fin N)) (a : ℕ) (ha : a ≤ N+1) :
    ((contract (edges E) (alphabet N)).filter (·<a)).length =
      a-1-(E.filter (fun i => i.val+2<a)).card := by
  rw [contract_rank (w:=alphabet N) (edges_desc E) (List.nodup_range' 1) (alphabet_marks E),
    alphabet_rank,min_eq_right (by omega)]
  rw [count_edges]

end Vincular.Runs
