import Statement
namespace Vincular
open OMA.S_mo_290487
/-- Number of new running minima in w below the current threshold t. -/
def below (t : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => (if x<t then 1 else 0) + below (min t x) xs

/-- A larger available value in an increasing run never contributes a record. -/
theorem below_skip {t : ℕ} (s w : List ℕ) (h : ∀ x∈s, t ≤ x) :
    below t (s++w) = below t w := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    simp only [List.cons_append, below, if_neg (Nat.not_lt.mpr hx), zero_add, min_eq_left hx]
    exact ih (fun y hy => h y (by simp [hy]))

theorem below_blocks (B : List (ℕ × List ℕ))
    (hs : ∀ b∈B, ∀ x∈b.2, b.1 ≤ x) (t : ℕ) :
    below t (B.flatMap fun b => b.1 :: b.2) = below t (B.map Prod.fst) := by
  induction B generalizing t with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.map_cons, below]
    rw [below_skip b.2 _ (fun x hx => le_trans (min_le_right _ _) (hs b (by simp) x hx))]
    rw [ih (fun b' hb => hs b' (by simp [hb]))]

def minPositions (w : Word) (t : ℕ) : ℕ :=
  ((positions w).filter fun i => leftMin w i && entry w i < t).length

private theorem cons_entry (x : ℕ) (xs : Word) (i : ℕ) :
    entry (x::xs) (i+1) = entry xs i := by simp [entry]

private theorem cons_leftMin (x : ℕ) (xs : Word) (i : ℕ) :
    leftMin (x::xs) (i+1) = (decide (entry xs i < x) && leftMin xs i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [leftMin, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.and_eq_true, cons_entry]
  constructor
  · intro h
    refine ⟨?_, fun j hj => ?_⟩
    · simpa [entry] using h 0 (by omega)
    · simpa [cons_entry] using h (j+1) (by omega)
  · rintro ⟨hx,hi⟩ j hj
    cases j with
    | zero => simpa [entry] using hx
    | succ j => simpa [cons_entry] using hi j (by omega)

theorem minPositions_eq_below (w : Word) (t : ℕ) : minPositions w t = below t w := by
  induction w generalizing t with
  | nil => simp [minPositions,positions,below]
  | cons x xs ih =>
    unfold minPositions
    rw [show positions (x::xs) = 0 :: (positions xs).map (·+1) by
      simp [positions, List.range_succ_eq_map]]
    simp only [List.filter_cons, List.filter_map, List.length_map]
    have h : (fun i => leftMin (x::xs) (i+1) && decide (entry (x::xs) (i+1)<t)) =
        (fun i => leftMin xs i && decide (entry xs i < min t x)) := by
      funext i
      rw [cons_leftMin, cons_entry]
      simp [lt_min_iff, Bool.and_comm, Bool.and_assoc, Bool.and_left_comm]
    have hz : leftMin (x::xs) 0 = true := rfl
    have ex : entry (x::xs) 0 = x := rfl
    simp only [Function.comp_def, h, hz, ex, Bool.true_and, below]
    change _ = _ + below (min t x) xs
    rw [← ih]
    by_cases ht : x<t <;> simp [ht,minPositions,Nat.add_comm]

/-- The precise record statistic in the catalogue is unchanged by expanding
each representative to a block of greater entries. -/
theorem below_eq_left_count (w : Word) (t : ℕ) (ht : ∀ x∈w, x<t) :
    below t w = ((positions w).filter (leftMin w)).length := by
  rw [← minPositions_eq_below]
  unfold minPositions
  congr 1
  apply List.filter_congr
  intro i hi
  have hii : i<w.length := List.mem_range.mp hi
  have hv : entry w i < t := by
    simpa [entry,hii] using ht w[i] (List.getElem_mem ..)
  simp [hv]

def suffixRecords : Word → ℕ
  | [] => 0
  | a::l => (if ∀ x∈l, a<x then 1 else 0) + suffixRecords l

theorem delete_nonrecord (p s : Word) (x : ℕ) (hx : ∃ z∈s, z ≤ x) :
    suffixRecords (p++x::s) = suffixRecords (p++s) := by
  obtain ⟨z,hz,hle⟩ := hx
  induction p with
  | nil =>
    have h : ¬∀ y∈s, x<y := fun t => (Nat.not_lt.mpr hle) (t z hz)
    simp [suffixRecords,h]
  | cons a p ih =>
    have h : (∀ y∈p++x::s, a<y) ↔ ∀ y∈p++s, a<y := by
      simp only [List.mem_append,List.mem_cons, forall_eq_or_imp, or_imp, forall_and]
      constructor
      · grind
      · rintro ⟨hp,hs⟩
        exact ⟨hp, fun y hy => hy ▸ (lt_of_lt_of_le (hs z hz) hle), hs⟩
    simp only [List.cons_append,suffixRecords, h, ih]

end Vincular
