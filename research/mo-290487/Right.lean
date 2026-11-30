import RightData

/-! The record statistic of the maps in SantaDemolisher's FindStat formalization. -/
namespace Vincular
open OMA.S_mo_290487

def cyclicVal (n i : ℕ) := (i+1)%n+1
def invPos (w : Word) (i : ℕ) := w.idxOf (cyclicVal w.length i)

theorem cv_last {n : ℕ} (h : 0<n) : cyclicVal n (n-1) = 1 := by
  simp [cyclicVal,show n-1+1=n by omega]

theorem cv_init {n i : ℕ} (hi : i<n-1) : cyclicVal n i=i+2 := by
  simp [cyclicVal,Nat.mod_eq_of_lt (show i+1<n by omega)]

theorem invPos_value {w : Word} (hw : StandardWord w) (hn : 0<w.length) (i : ℕ) :
    entry w (invPos w i) = cyclicVal w.length i ∧ invPos w i < w.length := by
  have hm : cyclicVal w.length i ∈ w := (std_mem hw _).mpr (by
    have := Nat.mod_lt (i+1) hn
    unfold cyclicVal; omega)
  exact ⟨entry_idx hm,List.idxOf_lt_length_iff.mpr hm⟩

theorem invPos_perm {w : Word} (hw : StandardWord w) (hn : 0<w.length) :
    ((positions w).map (invPos w)).Perm (positions w) := by
  have d : (positions w).Nodup := List.nodup_range
  have inj : ∀ i∈positions w, ∀ j∈positions w, invPos w i=invPos w j → i=j := by
    intro i hi j hj e
    simp [positions] at hi hj
    have eq := (invPos_value hw hn i).1.symm.trans ((congrArg (entry w) e).trans (invPos_value hw hn j).1)
    by_cases il : i=w.length-1 <;> by_cases jl : j=w.length-1
    · omega
    · rw [il,cv_last hn,cv_init (by omega)] at eq; omega
    · rw [jl,cv_last hn,cv_init (by omega)] at eq; omega
    · rw [cv_init (i:=i) (by omega),cv_init (i:=j) (by omega)] at eq; omega
  apply (List.perm_ext_iff_of_nodup (d.map_on inj) d).mpr
  intro t
  simp only [positions,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact (invPos_value hw hn i).2
  · intro ht
    have mv : entry w t ∈ w := get_entry ht ▸ List.getElem_mem ht
    have ⟨vpos,vle⟩ := (std_mem hw _).mp mv
    by_cases one : entry w t = 1
    · refine ⟨w.length-1,by omega,?_⟩
      rw [invPos,cv_last hn,←one,idx_entry (std_nodup hw) ht]
    · refine ⟨entry w t-2,by omega,?_⟩
      rw [invPos,cv_init (by omega),show entry w t-2+2=entry w t by omega,idx_entry (std_nodup hw) ht]

theorem ss_one {w : Word} (hw : StandardWord w) (hn : 0<w.length) :
    (simionSchmidt w).idxOf 1 = w.idxOf 1 := by
  have mo : 1∈w := (std_mem hw _).mpr (by omega)
  have hp := List.idxOf_lt_length_iff.mpr mo
  have lmin : leftMin w (w.idxOf 1)=true := by
    apply List.all_eq_true.mpr
    intro j hj
    have hl := List.mem_range.mp hj
    have hj' : j<w.length := by omega
    have mem : entry w j ∈ w := get_entry hj' ▸ List.getElem_mem hj'
    have pos := ((std_mem hw _).mp mem).1
    have ne : entry w j ≠ 1 := by
      intro e
      have eq := idx_entry (std_nodup hw) hj'
      rw [e] at eq
      omega
    simp [entry_idx mo]; omega
  have eo : entry (simionSchmidt w) (w.idxOf 1)=1 := by simp [ss_entry hp,lmin,entry_idx mo]
  have eq := idx_entry (std_nodup (ss_standard hw)) (i := w.idxOf 1) (ss_len w ▸ hp)
  rwa [eo] at eq

theorem after_one_gap {w : Word} (hw : StandardWord w) {i : ℕ} (lo : w.idxOf 1 < i) (hi : i<w.length) :
    i ∈ gaps w := by
  apply gap_mem.mpr
  refine ⟨hi,?_⟩
  have mo : 1∈w := (std_mem hw _).mpr (by omega)
  have mv : entry w i∈w := get_entry hi ▸ List.getElem_mem hi
  have pos := ((std_mem hw _).mp mv).1
  by_contra! h
  have ht : leftMin w i = true := by simpa using h
  have l := List.all_eq_true.mp ht _ (List.mem_range.mpr lo)
  simp [entry_idx mo] at l
  omega

theorem inv_entry {w : Word} {i : ℕ} (hi : i<w.length) :
    entry (invKreweras w) i = invPos w i + 1 := by
  have lt : i<(invKreweras w).length := by simpa [invKreweras,positions] using hi
  rw [get_entry lt]
  simp [invKreweras,positions,invPos,cyclicVal]

private theorem count_ge_range (n p : ℕ) :
    (List.range n).countP (fun i => decide (p ≤ i)) = n-p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.countP_append,ih]
    by_cases h : p≤n <;> simp [h] <;> omega

theorem rightRecords_transform {w : Word} (hw : StandardWord w) (hn : 0<w.length) :
    rightRecords (fun a b => a>b) (invKreweras (simionSchmidt w)) = w.length-w.idxOf 1 := by
  let s := simionSchmidt w
  have hs : StandardWord s := ss_standard hw
  have len : s.length=w.length := ss_len w
  have hsn : 0<s.length := by omega
  have ov : invPos s (s.length-1)=w.idxOf 1 := by rw [invPos,cv_last hsn,ss_one hw hn]
  have rpos : positions (invKreweras s) = positions s := by simp [positions,invKreweras]
  change rightRecords _ (invKreweras s) = _
  unfold rightRecords
  rw [rpos,←List.countP_eq_length_filter]
  let p := w.idxOf 1
  have rr : (positions s).countP (fun i => (positions s).all fun j =>
      decide (j ≤ i) || decide (entry (invKreweras s) i > entry (invKreweras s) j)) =
      (positions s).countP ((fun k => decide (p ≤ k)) ∘ invPos s) := by
    apply List.countP_congr
    intro i hi
    have ilt := List.mem_range.mp hi
    simp only [Function.comp_apply,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true]
    constructor
    · intro h
      have lj : s.length-1<s.length := by omega
      have sub := h (s.length-1) (List.mem_range.mpr lj)
      rw [inv_entry ilt,inv_entry lj,ov] at sub
      by_cases eq : i=s.length-1
      · rw [eq,ov]
      · dsimp [p]; omega
    · intro h j hj
      have jlt := List.mem_range.mp hj
      by_cases ij : j ≤ i
      · exact Or.inl ij
      right
      rw [inv_entry ilt,inv_entry jlt]
      have iv := (invPos_value hs hsn i)
      have jv := (invPos_value hs hsn j)
      have ne : invPos s i ≠ invPos s j := by
        intro e
        have eq := iv.1.symm.trans ((congrArg (entry s) e).trans jv.1)
        rw [cv_init (i:=i) (by omega)] at eq
        by_cases jl : j=s.length-1
        · rw [jl,cv_last hsn] at eq; omega
        · rw [cv_init (i:=j) (by omega)] at eq; omega
      by_cases jl : j=s.length-1
      · rw [jl,ov] at ne ⊢; dsimp [p] at h; omega
      have pv : invPos s i ≠ p := by
        intro e
        have mo : 1∈s := (std_mem hs _).mpr (by omega)
        have oneval : entry s p=1 := by
          change entry (simionSchmidt w) (w.idxOf 1)=1
          rw [←ss_one hw hn]; exact entry_idx mo
        rw [e,oneval,cv_init (by omega)] at iv
        omega
      by_contra! bad
      have hlt : invPos s i < invPos s j := by omega
      have gi := after_one_gap hw (i:=invPos s i) (by change p < _; omega) (by omega)
      have gj := after_one_gap hw (i:=invPos s j) (by change p < _; omega) (by omega)
      have dec := gap_falling gi gj hlt
      change entry s _ ≤ entry s _ at dec
      rw [iv.1,jv.1,cv_init (i:=i) (by omega),cv_init (i:=j) (by omega)] at dec
      omega
  rw [rr,←List.countP_map,(invPos_perm hs hsn).countP_congr (by intros; rfl)]
  exact (count_ge_range s.length p).trans (by rw [len])
end Vincular
