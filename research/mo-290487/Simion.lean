import RightData

namespace VincularSimion
open OMA.S_mo_290487

@[simp] theorem length_simion (w : Word) : (simionSchmidt w).length = w.length := Vincular.ss_len w

theorem record_iff {w : Word} {i : ℕ} : leftMin w i = true ↔ ∀ j < i, entry w i < entry w j := by
  simp [leftMin]

theorem no_triple (w : Word) {i j k : ℕ} (ij : i<j) (jk : j<k) (hk : k<w.length) :
    ¬(entry (simionSchmidt w) i < entry (simionSchmidt w) j ∧
       entry (simionSchmidt w) j < entry (simionSchmidt w) k) := by
  have same (a b : ℕ) (ab : a<b) (hb : b<w.length) (hr : leftMin w a = leftMin w b) :
      entry (simionSchmidt w) b ≤ entry (simionSchmidt w) a := by
    cases ha : leftMin w a with
    | false => exact Vincular.gap_falling (Vincular.gap_mem.mpr ⟨by omega, ha⟩) (Vincular.gap_mem.mpr ⟨hb, hr.symm.trans ha⟩) ab
    | true =>
      have hrec := hr.symm.trans ha
      have h := record_iff.mp hrec a ab
      simpa [Vincular.ss_entry (show a<w.length by omega), Vincular.ss_entry hb, ha, hrec] using h.le
  intro ⟨hij,hjk⟩
  have H₁ := same i j ij (by omega)
  have H₂ := same j k jk hk
  have H₃ := same i k (by omega) hk
  have pair : leftMin w i = leftMin w j ∨ leftMin w j = leftMin w k ∨ leftMin w i = leftMin w k := by
    cases leftMin w i <;> cases leftMin w j <;> cases leftMin w k <;> decide
  rcases pair with p|p|p
  · exact (Nat.not_lt_of_ge (H₁ p)) hij
  · exact (Nat.not_lt_of_ge (H₂ p)) hjk
  · exact (Nat.not_lt_of_ge (H₃ p)) (lt_trans hij hjk)

theorem one_fixed {w : Word} {p : ℕ} (hp : p<w.length) (one : entry w p=1)
    (lower : ∀ j < p, 1 < entry w j) : entry (simionSchmidt w) p = 1 := by
  have hrec : leftMin w p = true := record_iff.mpr (by simpa [one] using lower)
  simp [Vincular.ss_entry hp, hrec, one]

theorem perm_simion (w : Word) : (simionSchmidt w).Perm w := Vincular.ss_perm w

theorem entry_mem (w : Word) {i : ℕ} (hi : i<w.length) : entry w i ∈ w := by
  simp [entry, List.getElem?_eq_getElem hi]

theorem distinct {w : Word} (hn : w.Nodup) {i j : ℕ} (hi : i<w.length) (hj : j<w.length)
    (hne : i ≠ j) : entry w i ≠ entry w j := by
  simpa [entry, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using
    (mt (hn.getElem_inj_iff (i:=i) (j:=j) (hi:=hi) (hj:=hj)).mp hne)

theorem one_at {w : Word} (hn : w.Nodup) (positive : ∀ x ∈ w, 0<x) {p : ℕ}
    (hp : p < w.length) (one : entry w p = 1) : entry (simionSchmidt w) p = 1 := by
  apply one_fixed hp one
  intro i hip
  have hi : i < w.length := lt_trans hip hp
  have H := distinct hn hi hp (Nat.ne_of_lt hip)
  have P := positive _ (entry_mem w hi)
  omega

theorem two_before {w : Word} (hn : w.Nodup) (positive : ∀ x ∈ w, 0<x) {p q : ℕ}
    (hp : p < w.length) (one : entry w p = 1) (two : entry w q = 2) (hq : q < p) :
    entry (simionSchmidt w) q = 2 := by
  have bound := lt_trans hq hp
  have hrecord : leftMin w q = true := by
    apply record_iff.mpr
    intro i hiq
    have hi : i < w.length := lt_trans hiq bound
    have H := distinct hn hi hp (by omega)
    have G := distinct hn hi bound (by omega)
    have P := positive _ (entry_mem w hi)
    omega
  simp [Vincular.ss_entry bound, hrecord, two]

theorem two_after {w : Word} (hn : w.Nodup) (positive : ∀ x ∈ w, 0<x) {p q j : ℕ}
    (hq : q<w.length) (one : entry w p = 1) (two : entry w q = 2) (pq : p<q)
    (jpos : entry (simionSchmidt w) j = 2) : p<j := by
  by_contra! hle
  have hp : p < w.length := by omega
  have hj : j < w.length := by omega
  have sq : q < (simionSchmidt w).length := by simpa using hq
  have sp : p < (simionSchmidt w).length := by simpa using hp
  have sj : j < (simionSchmidt w).length := by simpa using hj
  have changed := perm_simion w
  have nd := changed.nodup_iff.mpr hn
  have opos := one_at hn positive hp one
  have memq : q ∈ Vincular.gaps w := by
    apply Vincular.gap_mem.mpr ⟨hq, ?_⟩
    cases h : leftMin w q with
    | false => rfl
    | true => have H := record_iff.mp h p pq; omega
  have memj : j ∈ Vincular.gaps w := by
    apply Vincular.gap_mem.mpr ⟨hj, ?_⟩
    cases h : leftMin w j with
    | false => rfl
    | true =>
      have ej : entry (simionSchmidt w) j = entry w j := by simp [Vincular.ss_entry hj, h]
      have H := distinct hn hj hq (by omega)
      omega
  have le := Vincular.gap_falling memj memq (by omega)
  have neq2 := distinct nd sq sj (by omega)
  have neq1 := distinct nd sq sp (by omega)
  have pos := positive _ (changed.mem_iff.mp (entry_mem _ sq))
  omega

theorem idx_entry {w : Word} (hn : w.Nodup) {j : ℕ} (hj : j < w.length) :
    w.idxOf (entry w j) = j := by
  simpa [entry, List.getElem?_eq_getElem hj] using hn.idxOf_getElem j hj

theorem entry_idx {w : Word} {x : ℕ} (hx : x ∈ w) : entry w (w.idxOf x) = x := by
  simp [entry, hx]

theorem idx_one {w : Word} (hn : w.Nodup) (positive : ∀ x ∈ w, 0<x) (one : 1∈w) :
    (simionSchmidt w).idxOf 1 = w.idxOf 1 := by
  have hp := List.idxOf_lt_length_iff.mpr one
  have os := one_at hn positive hp (entry_idx one)
  exact (congrArg (fun x => (simionSchmidt w).idxOf x) os.symm).trans
    (idx_entry ((perm_simion w).nodup_iff.mpr hn) (by simpa using hp))

theorem idx_two_before {w : Word} (hn : w.Nodup) (positive : ∀ x ∈ w, 0<x) (one : 1∈w) (two : 2∈w)
    (lt : w.idxOf 2 < w.idxOf 1) : (simionSchmidt w).idxOf 2 = w.idxOf 2 := by
  have hp := List.idxOf_lt_length_iff.mpr one
  have hq := List.idxOf_lt_length_iff.mpr two
  have os := two_before hn positive hp (entry_idx one) (entry_idx two) lt
  exact (congrArg (fun x => (simionSchmidt w).idxOf x) os.symm).trans
    (idx_entry ((perm_simion w).nodup_iff.mpr hn) (by simpa using hq))

theorem idx_two_after {w : Word} (hn : w.Nodup) (positive : ∀ x ∈ w, 0<x) (one : 1∈w) (two : 2∈w)
    (lt : w.idxOf 1 < w.idxOf 2) : w.idxOf 1 < (simionSchmidt w).idxOf 2 :=
  two_after hn positive (List.idxOf_lt_length_iff.mpr two) (entry_idx one) (entry_idx two) lt
    (entry_idx ((perm_simion w).mem_iff.mpr two))

theorem suffix_descending {w : Word} (hn : w.Nodup) (positive : ∀ x ∈ w, 0<x) (one : 1∈w)
    {i j : ℕ} (lb : w.idxOf 1 < i) (lt : i<j) (hj : j<w.length) :
    entry (simionSchmidt w) j < entry (simionSchmidt w) i := by
  have hi := lt_trans lt hj
  have hs := (perm_simion w).nodup_iff.mpr hn
  have hp := List.idxOf_lt_length_iff.mpr one
  have ne := distinct hs (i:=i) (j:=w.idxOf 1) (by simpa) (by simpa) (by omega)
  have neq := distinct hs (i:=i) (j:=j) (by simpa) (by simpa) (by omega)
  have os := one_at hn positive hp (entry_idx one)
  have pos := positive _ ((perm_simion w).mem_iff.mp (entry_mem (simionSchmidt w) (i:=i) (by simpa)))
  have nt := no_triple w lb lt hj
  omega

#print axioms no_triple
#print axioms perm_simion
#print axioms two_after

end VincularSimion
