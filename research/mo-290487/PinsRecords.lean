import PinsSuffix
import RecordTranspose

namespace Vincular.Pins
open Finset OMA.S_mo_290487

abbrev RMin {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Prop := ∀ j>i, π i<π j

theorem catalog_records {n : ℕ} (π : Equiv.Perm (Fin n)) :
    rightRecords (fun a b => a<b) (word π) = (univ.filter (RMin π)).card := by
  let w := word π
  let pred := fun i : ℕ => (positions w).all fun j => j ≤ i || entry w i < entry w j
  change ((positions w).filter pred).length = _
  have order : (List.finRange n).map Fin.val = positions w := by
    apply List.ext_getElem <;> simp [positions, w, word]
  rw [←order, List.filter_map, List.length_map]
  rw [←List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),List.toFinset_filter]
  congr 1
  ext i
  simp only [mem_filter, List.mem_toFinset,List.mem_finRange, Finset.mem_univ,true_and,Function.comp_apply]
  change ((positions w).all _) = true ↔ _
  rw [List.all_eq_true]
  constructor
  · intro H j hj
    have hv := H j.val (by simpa [positions,w] using j.isLt)
    simpa [entry_word, w, Nat.not_le.mpr hj] using hv
  · intro H j hj
    have jlt : j<n := by simpa [positions,w] using hj
    let k : Fin n := ⟨j,jlt⟩
    by_cases lt : i < k
    · have e := H k lt
      change (decide (k.val ≤ i.val) || decide (entry (word π) i.val < entry (word π) k.val)) = true
      simpa [entry_word, Nat.not_le.mpr lt] using e
    · have le : j ≤ i.val := le_of_not_gt lt
      simp [le]

theorem record_value_le {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin n} (h : RMin π i) : π i ≤ i := by
  have inc : (Iic (π i)).map π.symm.toEmbedding ⊆ Iic i := by
    intro j mem
    rcases mem_map.mp mem with ⟨a,ha,rfl⟩
    rw [mem_Iic]
    change π.symm a ≤ i
    by_contra! gt
    have hh := h _ gt
    rw [π.apply_symm_apply] at hh
    exact (not_lt_of_ge (mem_Iic.mp ha)) hh
  have card := card_le_card inc
  simpa [Fin.card_Iic] using card

private theorem later_record {n : ℕ} (π : Equiv.Perm (Fin n)) {i : Fin n} (h : ¬RMin π i) :
    ∃ j>i, π j < π i ∧ RMin π j := by
  simp only [RMin,not_forall,not_lt] at h
  obtain ⟨j,lt,le⟩ := h
  have strict : π j < π i := lt_of_le_of_ne le (π.injective.ne lt.ne')
  let A := univ.filter (fun j => i<j ∧ π j < π i)
  have nonempty : A.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,lt,strict⟩⟩
  let t := A.max' nonempty
  have ht := (mem_filter.mp (A.max'_mem nonempty)).2
  refine ⟨t,ht.1,ht.2,?_⟩
  intro k hk
  by_contra! wrong
  have low : π k < π t := lt_of_le_of_ne wrong (π.injective.ne hk.ne')
  have km : k∈A := mem_filter.mpr ⟨mem_univ _,lt_trans ht.1 hk,lt_trans low ht.2⟩
  exact (not_lt_of_ge (A.le_max' k km)) hk

private theorem rank_lt_iff {n : ℕ} (G : Graph (Fin n)) (h : Compatible G)
    (π : {π : Equiv.Perm (Fin n) // Matches G π}) (i j : Fin (n-(slots G).card)) :
    compress G h π i < compress G h π j ↔ π.val (slotOrder G i).val < π.val (slotOrder G j).val := by
  rw [←compress_at,←compress_at];exact (letterOrder G h).lt_iff_lt.symm

/-- After the pinned 1, deleted entries are never suffix minima. Every
failure of the record test has a later genuine minimum as a witness. -/
theorem compressed_record_iff {n : ℕ} (G : Graph (Fin n)) (h : Compatible G)
    (π : {π : Equiv.Perm (Fin n) // Matches G π}) (p : Fin n)
    (dead : ∀ j∈slots G, p<j → ¬ RMin π.val j)
    (i : Fin (n-(slots G).card)) (hi : p < (slotOrder G i).val) :
    RMin (compress G h π) i ↔ RMin π.val (slotOrder G i).val := by
  constructor
  · intro rec
    by_contra bad
    obtain ⟨j,ij,low,good⟩ := later_record _ bad
    have free : j∉ slots G := fun mem => dead j mem (lt_trans hi ij) good
    let v : OpenSlots G := ⟨j,free⟩
    let k := (slotOrder G).symm v
    have actual : (slotOrder G k).val=j := by simp [k,v]
    have lt : i<k := (slotOrder G).lt_iff_lt.mp (by change (slotOrder G i).val < (slotOrder G k).val; simpa only [actual])
    have e := (rank_lt_iff G h π i k).mp (rec k lt)
    rw [actual] at e
    exact (not_lt_of_ge e.le) low
  · intro rec j ij
    apply (rank_lt_iff G h π i j).mpr
    exact rec _ ((slotOrder G).strictMono ij)

/-- Complete record count after deleting a family of prescribed positions.
`lowest` identifies the unique global minimum, and `dead` certifies that
none of the pinned slots after that minimum was itself a record. -/
theorem count_compressed_records {n : ℕ} (G : Graph (Fin n)) (h : Compatible G)
    (π : {π : Equiv.Perm (Fin n) // Matches G π}) (p : Fin n)
    (lowest : ∀ j ≠ p, π.val p < π.val j) (dead : ∀ j∈slots G, p<j → ¬RMin π.val j) :
    rightRecords (fun a b => a<b) (word π.val) =
      1 + (rightRecSet (compress G h π) (after G p).card).card := by
  let T := univ.filter (fun i => p < i ∧ RMin π.val i)
  have rest : (univ.filter (RMin π.val)) = insert p T := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert]
    change RMin π.val i ↔ i=p ∨ i∈T
    constructor
    · intro rec
      rcases lt_trichotomy i p with lt|e|gt
      · exact False.elim ((not_lt_of_ge (lowest i lt.ne).le) (rec p lt))
      · exact Or.inl e
      · exact Or.inr (mem_filter.mpr ⟨mem_univ _,gt,rec⟩)
    · rintro (rfl|r)
      · exact fun j hj => lowest j hj.ne'
      · exact (mem_filter.mp r).2.2
  have notMem : p∉T := by simp [T]
  have he (i : Fin (n-(slots G).card)) : i.rev.val < (after G p).card ↔ p<(slotOrder G i).val := by
    rw [after_ranks,Fin.val_rev]
    have bound := i.isLt
    omega
  have align : (rightRecSet (compress G h π) (after G p).card).card=T.card := by
    apply Finset.card_bij (fun i _ => (slotOrder G i).val)
    · intro i hi
      obtain ⟨rev,rec⟩ := (mem_filter.mp hi).2
      have gt := (he i).mp rev
      exact mem_filter.mpr ⟨mem_univ _,gt,(compressed_record_iff G h π p dead i gt).mp rec⟩
    · intro i _ j _ eq;exact (slotOrder G).injective (Subtype.ext eq)
    · intro j hj
      obtain ⟨gt,rec⟩ := (mem_filter.mp hj).2
      have free : j∉slots G := fun mem => dead j mem gt rec
      let i := (slotOrder G).symm (⟨j,free⟩ : OpenSlots G)
      have orig : (slotOrder G i).val=j := by simp [i]
      have above : p < (slotOrder G i).val := orig ▸ gt
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,(he _).mpr above,
        (compressed_record_iff G h π p dead i above).mpr (orig ▸ rec)⟩,orig⟩
  rw [catalog_records,rest,card_insert_of_notMem notMem,align,Nat.add_comm]

private theorem smallest {N : ℕ} {π : Equiv.Perm (Fin (N+1))} {p : Fin (N+1)} (h : π p=0) :
    ∀ j≠p, π p < π j := by
  intro j ne
  have distinct := π.injective.ne ne
  rw [h] at distinct ⊢
  exact Fin.pos_iff_ne_zero.mpr distinct

private theorem mark_dead {N : ℕ} {J : Finset (Fin N)} {π : Equiv.Perm (Fin (N+1))}
    (matched : Matches (marks J) π) (j : Fin (N+1)) (mem : j∈slots (marks J)) : ¬RMin π j := by
  rw [slots_marks] at mem
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp mem
  have fixed := matches_marks.mp matched a ha
  intro rec
  have le := record_value_le rec
  change π a.castSucc ≤ a.castSucc at le
  rw [fixed] at le
  exact (Nat.not_succ_le_self a.val) le

theorem one_records {N : ℕ} (J : Finset (Fin N)) (p : Fin (N+1)) (h : Compatible (onePins J p))
    (π : {π : Equiv.Perm (Fin (N+1)) // Matches (onePins J p) π}) :
    rightRecords (fun a b => a<b) (word π.val) =
      1 + (rightRecSet (compress _ h π) (N-p.val-(J.filter (fun j => p.val<j.val)).card)).card := by
  obtain ⟨one,matched⟩ := matches_insert.mp π.property
  rw [← after_one]
  apply count_compressed_records _ _ _ p (smallest one)
  intro j mem gt
  rw [onePins,slots_insert,mem_insert] at mem
  exact mark_dead matched j (mem.resolve_left gt.ne')

theorem two_records {N : ℕ} (J : Finset (Fin (N+1))) {p q : Fin (N+2)} (qp : q<p)
    (h : Compatible (twoPins J p q)) (π : {π : Equiv.Perm (Fin (N+2)) // Matches (twoPins J p q) π}) :
    rightRecords (fun a b => a<b) (word π.val) =
      1 + (rightRecSet (compress _ h π) (N+1-p.val-(J.filter (fun j => p.val<j.val)).card)).card := by
  obtain ⟨_,one,matched⟩ := (matches_insert.mp π.property).imp_right matches_insert.mp
  rw [← after_one,←after_two J qp]
  apply count_compressed_records _ _ _ p (smallest one)
  intro j mem gt
  rw [twoPins,slots_insert,onePins,slots_insert,mem_insert,mem_insert] at mem
  exact mark_dead matched j ((mem.resolve_left (lt_trans qp gt).ne').resolve_left gt.ne')

#print axioms one_records
#print axioms two_records
end Vincular.Pins
