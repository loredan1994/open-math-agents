import RunsFiberCounts
namespace Vincular.Runs
open OMA.S_mo_290487

theorem left_nonempty_first {n a r : ℕ} {E : Finset (Fin (n+1))} {k : Option ℕ}
    (h : (leftSlice k a r E).Nonempty) : 0<a ∧ a≤n+2 ∧ ∀ i∈E,i.val+2≠a := by
  obtain ⟨π,hπ⟩ := h
  obtain ⟨marks,obs,_⟩ := (leftSlice_mem _ _ _ _ _).mp hπ
  have first : starts a (word π) := (start_entry _ _).mpr obs.2
  let w := markedWords E ⟨π,marks⟩
  have pres := (canonical_starts E w a).mp first
  exact surviving_mem.mp ((canonicalEquiv E w).property.mem_iff.mp (starts_mem pres))

theorem left_nonempty_pair {n k a r : ℕ} {E : Finset (Fin (n+1))}
    (hk : 0<k) (h : (leftSlice (some k) a r E).Nonempty) :
    a<n+2-k ∧ k≤n+2 ∧ (if a∈edges E then n+2-k=a+1 else ∀ i∈E,i.val+2≠n+2-k) := by
  obtain ⟨π,hπ⟩ := h
  obtain ⟨marks,obs,_⟩ := (leftSlice_mem _ _ _ _ _).mp hπ
  obtain ⟨ab,hk',pair⟩ := (leftObs_positive _ hk).mp obs
  refine ⟨ab,hk',?_⟩
  let w := markedWords E ⟨π,marks⟩
  have pres := (canonical_two E w a (n+2-k)).mp pair
  split_ifs at pres ⊢ with h
  · exact pres.1
  · exact (surviving_mem.mp ((canonicalEquiv E w).property.mem_iff.mp (startsTwo_mem pres).2)).2.2

theorem none_forbidden {n a r : ℕ} (E : Finset (Fin (n+1)))
    (forb : ¬∀ i∈E,i.val+2≠a) : (leftSlice none a r E).card=0 := by
  by_contra nz
  exact forb (left_nonempty_first (Finset.card_pos.mp (Nat.pos_of_ne_zero nz))).2.2

theorem some_forbidden {n k a r : ℕ} (E : Finset (Fin (n+1))) (hk : 0<k)
    (forb : ¬((∀ i∈E,i.val+2≠a) ∧ (∀ i∈E,i.val+2=n+2-k ↔ i.val+1=a))) :
    (leftSlice (some k) a r E).card=0 := by
  by_contra nz
  have ne := Finset.card_pos.mp (Nat.pos_of_ne_zero nz)
  refine forb ⟨(left_nonempty_first ne).2.2,?_⟩
  have h := (left_nonempty_pair hk ne).2.2
  by_cases active : a∈edges E
  · simp only [active,if_true] at h
    intro i hi
    omega
  · simp only [active,if_false] at h
    intro i hi
    have miss : i.val+1≠a := fun eq => active (mem_edges.mpr ⟨i,hi,eq.symm⟩)
    simp [miss,h i hi]

end Vincular.Runs
