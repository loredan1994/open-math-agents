import Statement

/-! Structural properties of SantaDemolisher's formalization of FindStat's
Simion–Schmidt and inverse Kreweras maps (MathOverflow 290487). -/
namespace Vincular

open OMA.S_mo_290487

def StandardWord (w : Word) : Prop := w.Perm ((List.range w.length).map (·+1))

theorem get_entry {w : Word} {i : ℕ} (hi : i<w.length) : entry w i = w[i] := by
  simp [entry, List.getElem?_eq_getElem hi]

theorem entry_positions (w : Word) : (positions w).map (entry w) = w := by
  apply List.ext_getElem (by simp [positions])
  intro i h₁ h₂
  simp [positions, get_entry h₂]

theorem std_mem {w : Word} (h : StandardWord w) (x : ℕ) :
    x∈w ↔ 0<x ∧ x≤w.length := by
  rw [h.mem_iff,List.mem_map]
  simp only [List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩; omega
  · rintro ⟨pos,le⟩
    exact ⟨x-1,by omega,by omega⟩

theorem std_nodup {w : Word} (h : StandardWord w) : w.Nodup :=
  h.nodup_iff.mpr (List.nodup_range.map (by intro i j h; exact Nat.succ.inj h))

theorem idx_entry {w : Word} (hw : w.Nodup) {i : ℕ} (hi : i<w.length) :
    w.idxOf (entry w i) = i := by rw [get_entry hi]; exact hw.idxOf_getElem i hi

theorem entry_idx {w : Word} {v : ℕ} (hv : v ∈ w) : entry w (w.idxOf v) = v := by
  have := List.idxOf_lt_length_iff.mpr hv
  rw [get_entry this,List.getElem_idxOf]

def gaps (w : Word) := (positions w).filter (fun i => !(leftMin w i))
def sortedGaps (w : Word) := ((gaps w).map (entry w)).mergeSort (fun a b => a ≥ b)
def gapRank (w : Word) (i : ℕ) := ((gaps w).filter (· < i)).length

theorem ss_len (w : Word) : (simionSchmidt w).length = w.length := by
  simp [simionSchmidt,positions]

theorem ss_entry {w : Word} {i : ℕ} (hi : i<w.length) :
    entry (simionSchmidt w) i = if leftMin w i then entry w i else entry (sortedGaps w) (gapRank w i) := by
  have lt : i < (simionSchmidt w).length := by simpa [ss_len] using hi
  rw [get_entry lt]
  simp [simionSchmidt,positions,gaps,gapRank,sortedGaps]

private theorem count_before (l : List ℕ) (asc : l.Pairwise (·<·)) (i : ℕ) (hi : i<l.length) :
    (l.filter (· < l[i])).length = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨all,tail⟩ := List.pairwise_cons.mp asc
    cases i with
    | zero =>
      have none : xs.filter (· < x) = [] := List.filter_eq_nil_iff.mpr (by
        intro t ht; have := all t ht; simp; omega)
      simp [none]
    | succ i =>
      have lt : i<xs.length := by simpa using hi
      have xt := all xs[i] (List.getElem_mem ..)
      simp [xt,ih tail i lt]

private theorem gapAsc (w : Word) : (gaps w).Pairwise (·<·) :=
  List.pairwise_lt_range.filter _

private theorem gap_elems (w : Word) :
    (gaps w).map (fun i => entry (sortedGaps w) (gapRank w i)) = sortedGaps w := by
  have len : (sortedGaps w).length = (gaps w).length := by simp [sortedGaps]
  apply List.ext_getElem (by simpa only [List.length_map] using len.symm)
  intro i hi hj
  have lt : i<(gaps w).length := by omega
  simp only [List.getElem_map, gapRank,count_before _ (gapAsc w) i lt,get_entry hj]

theorem ss_perm (w : Word) : (simionSchmidt w).Perm w := by
  let f (i : ℕ) := if leftMin w i then entry w i else entry (sortedGaps w) (gapRank w i)
  let recs := (positions w).filter (leftMin w)
  have hp : (recs++gaps w).Perm (positions w) := List.filter_append_perm .. 
  have records : recs.map f = recs.map (entry w) := by
    apply List.map_congr_left
    intro i hi
    have hr := (List.mem_filter.mp hi).2
    simp [f,hr]
  have holes : (gaps w).map f = sortedGaps w := by
    rw [←gap_elems w]
    apply List.map_congr_left
    intro i hi
    have hr : leftMin w i = false := by simpa using (List.mem_filter.mp hi).2
    simp [f,hr]
  change ((positions w).map f).Perm w
  have p := (hp.map f).symm
  simp only [List.map_append,records,holes] at p
  have q := hp.map (entry w)
  rw [List.map_append] at q
  have e := p.trans (((List.mergeSort_perm _ _).append_left _).trans q)
  rwa [entry_positions w] at e

theorem ss_standard {w : Word} (hw : StandardWord w) : StandardWord (simionSchmidt w) := by
  simpa only [StandardWord,ss_len] using (ss_perm w).trans hw

theorem gap_mem {w : Word} {i : ℕ} : i ∈ gaps w ↔ i<w.length ∧ leftMin w i=false := by
  simp [gaps,positions]

theorem gap_falling {w : Word} {i j : ℕ} (hi : i∈gaps w) (hj : j∈gaps w) (lt : i<j) :
    entry (simionSchmidt w) j ≤ entry (simionSchmidt w) i := by
  have ha := gapAsc w
  have xi := List.idxOf_lt_length_iff.mpr hi
  have xj := List.idxOf_lt_length_iff.mpr hj
  let G := gaps w
  have ix : G[G.idxOf i]=i := List.getElem_idxOf xi
  have jx : G[G.idxOf j]=j := List.getElem_idxOf xj
  have ij : G.idxOf i < G.idxOf j := by
    rcases lt_trichotomy (G.idxOf i) (G.idxOf j) with l|e|g
    · exact l
    · have : i=j := by
        calc
          i = entry G (G.idxOf i) := (entry_idx hi).symm
          _ = entry G (G.idxOf j) := by rw [e]
          _ = j := entry_idx hj
      omega
    · have rev := List.pairwise_iff_getElem.mp ha _ _ xj xi g
      change G[G.idxOf j] < G[G.idxOf i] at rev
      omega
  obtain ⟨ui,fi⟩ := gap_mem.mp hi
  obtain ⟨uj,fj⟩ := gap_mem.mp hj
  rw [ss_entry ui,ss_entry uj,fi,fj]
  simp only [Bool.false_eq_true,if_false]
  have ri : gapRank w i = G.idxOf i := by
    have eq := count_before G ha (G.idxOf i) xi
    rw [ix] at eq
    exact eq
  have rj : gapRank w j = G.idxOf j := by
    have eq := count_before G ha (G.idxOf j) xj
    rw [jx] at eq
    exact eq
  have sl : (sortedGaps w).length = G.length := by simp [sortedGaps,G]
  have sorted : (sortedGaps w).Pairwise (·≥·) := by
    simpa [sortedGaps] using List.pairwise_mergeSort (le:=fun a b : ℕ => decide (a≥b))
      (by intros; simp_all; omega) (by intros; simp; omega) ((gaps w).map (entry w))
  rw [ri,rj,get_entry (w:=sortedGaps w) (i:=G.idxOf i) (by rw [sl]; exact xi),
      get_entry (w:=sortedGaps w) (i:=G.idxOf j) (by rw [sl]; exact xj)]
  apply List.pairwise_iff_getElem.mp sorted _ _ _ _ ij

end Vincular
