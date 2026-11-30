import OMAStatements.S_mo_290487

/-!
# Equidistribution of the two anchored pattern counts

FindStat posed the problem on [MathOverflow](https://mathoverflow.net/questions/290487).
The word operations Mp00068 and Mp00089 and the two pattern statistics below use
SantaDemolisher’s merged statement verbatim through its import. This file proves
the first conjunct for every permutation size, including zero and one.

Proof by Loredan Calimanu (@loredan1994) with Codex. The first-two-entry count
is taken to a position gap by an explicit equivalence of permutations. Sorting
the holes in the Simion–Schmidt word preserves the gap. In the transformed word,
any counted increasing triple ends at the final position, giving the same gap.
-/

namespace Vincular
open OMA.S_mo_290487
/-- Move the first letter to its reflected position. Arrange the two intervals
on either side of the letter in the order needed for the anchor gap. -/
def letterMap {n : ℕ} (a : Fin n) : Equiv.Perm (Fin n) where
  toFun x := ⟨if x.val = a.val then n-1-a.val else if a.val < x.val then x.val-a.val-1 else n-a.val+x.val, by
    have := x.isLt; have := a.isLt; split <;> (try split) <;> omega⟩
  invFun y := ⟨if y.val = n-1-a.val then a.val else if y.val < n-1-a.val then y.val+a.val+1 else y.val-(n-a.val), by
    have := y.isLt; have := a.isLt; split <;> (try split) <;> omega⟩
  left_inv x := by
    apply Fin.ext
    have := x.isLt; have := a.isLt
    dsimp only
    split_ifs <;> omega
  right_inv x := by
    apply Fin.ext
    have := x.isLt; have := a.isLt
    dsimp only
    split_ifs <;> omega

@[simp] theorem letterMap_self {n} (a : Fin n) : letterMap a a = a.rev := by
  apply Fin.ext
  simp [letterMap, Fin.rev]
  omega

def anchorForward {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) :=
  (π.trans (letterMap (π 0))).symm

def anchorBackward {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :=
  σ.symm.trans (letterMap (σ.symm 0).rev).symm

def anchorEquiv (n : ℕ) [NeZero n] : Equiv.Perm (Equiv.Perm (Fin n)) where
  toFun := anchorForward
  invFun := anchorBackward
  left_inv π := by
    ext i
    simp [anchorForward, anchorBackward]
  right_inv σ := by
    have h : (letterMap (σ.symm 0).rev).symm (σ.symm 0) = (σ.symm 0).rev := by
      apply (letterMap (σ.symm 0).rev).injective
      simp
    ext i
    simp [anchorForward,anchorBackward,h]

abbrev word {n : ℕ} (π : Equiv.Perm (Fin n)) : Word :=
  List.ofFn fun i => (π i).val + 1

@[simp] theorem entry_word {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    entry (word π) i.val = (π i).val+1 := by
  simp [entry, word, i.isLt]

theorem idxOf_word {n : ℕ} (π : Equiv.Perm (Fin n)) (a : Fin n) :
    (word π).idxOf (a.val+1) = (π.symm a).val := by
  have hn : (word π).Nodup := List.nodup_ofFn_ofInjective
    (fun _ _ h => π.injective (Fin.ext (Nat.add_right_cancel h)))
  have hi : (π.symm a).val < (word π).length := by simpa [word] using (π.symm a).isLt
  simpa [word] using hn.idxOf_getElem (π.symm a).val hi

theorem word_perm {n} (π : Equiv.Perm (Fin n)) :
    (word π).Perm ((List.range n).map (·+1)) := by
  have he : (List.range n).map (·+1) = List.ofFn (fun i : Fin n => i.val+1) := by
    apply List.ext_getElem <;> simp
  rw [he]
  exact π.ofFn_comp_perm (fun i : Fin n => i.val+1)

end Vincular

namespace Vincular
open OMA.S_mo_290487

theorem filter_range_gt (n b : ℕ) :
    ((List.range n).filter (fun k => decide (b < k+1))).length = n-b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : b ≤ n <;> simp [List.filter_cons, h, Nat.lt_succ_iff] <;> omega

theorem entries_map (w : Word) : (positions w).map (entry w) = w := by
  apply List.ext_getElem
  · simp [positions]
  · intro i _ h
    simp [positions,entry,h]

theorem anchoredTwo_asc (w : Word) (hu : w.Perm ((List.range w.length).map (·+1)))
    (ha : entry w 0 < entry w 1) :
    anchoredTwo w = w.length - entry w 1 := by
  have he : ((positions w).filter fun k =>
      1 < k && entry w 0 < entry w 1 && entry w 1 < entry w k) =
      ((positions w).filter fun k => decide (entry w 1 < entry w k)) := by
    apply List.filter_congr
    intro k hk
    by_cases h : 1 < k
    · simp [h, ha]
    · interval_cases k <;> simp [ha, Nat.not_lt.mpr ha.le]
  rw [anchoredTwo, he]
  let p := fun v : ℕ => decide (entry w 1 < v)
  have heq : ((positions w).filter (p ∘ entry w)).length = (w.filter p).length := by
    conv_rhs => rw [← entries_map w, List.filter_map, List.length_map]
  change ((positions w).filter (p ∘ entry w)).length = _
  rw [heq, (hu.filter p).length_eq, List.filter_map, List.length_map]
  exact filter_range_gt _ _

theorem anchoredTwo_eval {n : ℕ} (π : Equiv.Perm (Fin (n+2))) :
    anchoredTwo (word π) = if (π 0).val < (π 1).val then n+1-(π 1).val else 0 := by
  have a : entry (word π) 0 = (π 0).val+1 := entry_word π 0
  have b : entry (word π) 1 = (π 1).val+1 := by simpa using entry_word π 1
  by_cases h : (π 0).val < (π 1).val
  · rw [if_pos h, anchoredTwo_asc]
    · rw [b]
      simp only [word, List.length_ofFn]
      omega
    · simpa [word] using word_perm π
    · omega
  · rw [if_neg h, anchoredTwo]
    have hd : ¬ entry (word π) 0 < entry (word π) 1 := by omega
    simp only [decide_eq_false hd, Bool.and_false, Bool.false_and ]
    simp
end Vincular

namespace Vincular
open OMA.S_mo_290487

theorem anchor_gap {n} (π : Equiv.Perm (Fin (n+2))) :
    anchoredTwo (word π) =
      ((word (anchorEquiv (n+2) π)).idxOf 1) -
      ((word (anchorEquiv (n+2) π)).idxOf 2) - 1 := by
  have hp := idxOf_word (anchorEquiv (n+2) π) (0 : Fin (n+2))
  have hq := idxOf_word (anchorEquiv (n+2) π) (1 : Fin (n+2))
  simp only [Fin.val_zero, Fin.val_one] at hp hq
  rw [anchoredTwo_eval, hp, hq]
  change _ = (letterMap (π 0) (π 0)).val - (letterMap (π 0) (π 1)).val - 1
  have hne : (π 1).val ≠ (π 0).val := by
    intro e
    have e' : (1 : Fin (n+2)) = 0 := π.injective (Fin.ext e)
    simp at e'
  have h0 := (π 0).isLt
  have h1 := (π 1).isLt
  simp only [letterMap, Equiv.coe_fn_mk, if_pos rfl, if_neg hne]
  split_ifs <;> omega

theorem distribution_congr_equiv {α : Type} (n : ℕ) (f g : Word → α)
    (e : Equiv.Perm (Equiv.Perm (Fin n))) (h : ∀ π, f (word π) = g (word (e π))) :
    distribution n f = distribution n g := by
  let G := fun π : Equiv.Perm (Fin n) => g (word π)
  have he : (fun π : Equiv.Perm (Fin n) => f (word π)) = G ∘ e := funext h
  change Multiset.map _ _ = Multiset.map G _
  rw [he, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem left_gap_distribution (n : ℕ) :
    distribution (n+2) anchoredTwo =
      distribution (n+2) (fun w => w.idxOf 1 - w.idxOf 2 - 1) :=
  distribution_congr_equiv _ _ _ (anchorEquiv _) anchor_gap

end Vincular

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

theorem inv_entry {w : Word} {i : ℕ} (hi : i<w.length) :
    entry (invKreweras w) i = invPos w i + 1 := by
  have lt : i<(invKreweras w).length := by simpa [invKreweras,positions] using hi
  rw [get_entry lt]
  simp [invKreweras,positions,invPos,cyclicVal]

end Vincular

/-! In the inverse Kreweras map of a 123-avoiding word, every anchored
increasing triple ends at the final entry (the original position of 1).
This uses SantaDemolisher's formalization of FindStat Mp00089. -/
namespace Vincular
open OMA.S_mo_290487

private theorem count_open_range (n a b : ℕ) :
    (List.range n).countP (fun k => decide (a<k ∧ k<b)) = min n b - (a+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.countP_append,ih]
    by_cases h : a<n ∧ n<b <;> simp [h] <;> omega

private theorem count_good (l : List ℕ) (f : ℕ → Bool) :
    (l.map (fun i => if f i then 1 else 0)).sum = l.countP f := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih,List.countP_cons,Nat.add_comm]

theorem anchoredOne_inv {s : Word} (hs : StandardWord s) (hn : 2 ≤ s.length)
    (avoid : ∀ {i j k : ℕ}, i < j → j < k → k < s.length →
      ¬ (entry s i < entry s j ∧ entry s j < entry s k)) :
    anchoredOne (invKreweras s) = s.idxOf 1 - s.idxOf 2 - 1 := by
  have pos : 0<s.length := by omega
  let v := invKreweras s
  let last := s.length-1
  have hlast : last<s.length := by dsimp [last]; omega
  let p := s.idxOf 1
  let q := s.idxOf 2
  have p_lt : p<s.length := List.idxOf_lt_length_iff.mpr ((std_mem hs _).mpr (by omega))
  have zero_val : invPos s 0=q := by
    dsimp [q,invPos]
    rw [cv_init (show 0<s.length-1 by omega)]
  have last_val : invPos s last=p := by simp [last,invPos,p,cv_last pos]
  have vpos : positions v=positions s := by simp [v,positions,invKreweras]
  let test (j k : ℕ) : Bool := decide (0<j) && decide (j<k) &&
    decide (entry v 0<entry v j) && decide (entry v j<entry v k)
  let good (j : ℕ) := decide (q < invPos s j ∧ invPos s j<p)
  have test_iff (j k : ℕ) (hj : j<s.length) (hk : k<s.length) :
      test j k = true ↔ good j=true ∧ k=last := by
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,good, v,inv_entry pos,inv_entry hj,inv_entry hk,zero_val]
    constructor
    · rintro ⟨⟨⟨jpos,jk⟩,qj⟩,jk'⟩
      have kl : k=last := by
        by_contra ne
        have k_lt : k<s.length-1 := by change k≠s.length-1 at ne; omega
        have hm := avoid (i:=invPos s 0) (j:=invPos s j) (k:=invPos s k)
          (by omega) (by omega) (invPos_value hs pos k).2
        have e0 := (invPos_value hs pos 0).1
        have ej := (invPos_value hs pos j).1
        have ek := (invPos_value hs pos k).1
        rw [e0,ej,ek,cv_init (i:=0) (by omega),cv_init (i:=j) (by omega),cv_init k_lt] at hm
        omega
      subst k
      rw [last_val] at jk'
      exact ⟨⟨by omega,by omega⟩,rfl⟩
    · rintro ⟨⟨qj,jp⟩,rfl⟩
      have nz : j≠0 := by intro e; rw [e,zero_val] at qj; omega
      have nl : j≠last := by intro e; rw [e,last_val] at jp; omega
      rw [last_val]
      dsimp [last] at *
      omega
  have inner (j : ℕ) (hj : j∈positions s) :
      ((positions s).filter (test j)).length = if good j then 1 else 0 := by
    rw [←List.countP_eq_length_filter]
    by_cases h : good j=true
    · simp only [h,if_true]
      calc
        _ = (positions s).countP (fun k => k==last) := by
          apply List.countP_congr
          intro k hk
          simp [test_iff j k (List.mem_range.mp hj) (List.mem_range.mp hk),h]
        _ = 1 := by
          rw [←List.count_eq_countP,positions,List.count_range,if_pos hlast]
    · simp only [h]
      calc
        _ = (positions s).countP (fun _ => false) := by
          apply List.countP_congr
          intro k hk
          simp [test_iff j k (List.mem_range.mp hj) (List.mem_range.mp hk),h]
        _ = 0 := by simp
  change anchoredOne v=_
  unfold anchoredOne
  rw [vpos]
  change ((positions s).map (fun j => ((positions s).filter (test j)).length)).sum=_
  rw [List.map_congr_left inner,count_good]
  change (positions s).countP ((fun i => decide (q < i ∧ i<p)) ∘ invPos s)=_
  rw [←List.countP_map,(invPos_perm hs pos).countP_congr (by intros; rfl)]
  rw [positions,count_open_range,min_eq_right (by omega)]
  dsimp [p,q]
  omega

end Vincular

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

end VincularSimion

/-! The gap statistic and the unrefined assertion of the FindStat question. -/
namespace Vincular
open OMA.S_mo_290487

theorem ss_gap {w : Word} (hw : StandardWord w) (hn : 2≤w.length) :
    (simionSchmidt w).idxOf 1 - (simionSchmidt w).idxOf 2 - 1 = w.idxOf 1 - w.idxOf 2 - 1 := by
  have nd := std_nodup hw
  have pos : ∀ x∈w, 0<x := fun x h => ((std_mem hw x).mp h).1
  have one : 1 ∈ w := (std_mem hw 1).mpr ⟨by omega,by omega⟩
  have two : 2 ∈ w := (std_mem hw 2).mpr ⟨by omega,hn⟩
  rw [VincularSimion.idx_one nd pos one]
  by_cases h : w.idxOf 2 < w.idxOf 1
  · rw [VincularSimion.idx_two_before nd pos one two h]
  · have ne : w.idxOf 1 ≠ w.idxOf 2 := by simp [List.idxOf_inj one]
    have lt := VincularSimion.idx_two_after nd pos one two (by omega)
    omega

private theorem small_anchor {w : Word} (h : w.length≤1) :
    anchoredTwo w = anchoredOne (invKreweras (simionSchmidt w)) := by
  rcases w with _|⟨a,_|⟨b,l⟩⟩
  · rfl
  · simp [anchoredOne,anchoredTwo,invKreweras,simionSchmidt,positions, leftMin, List.range_succ]
  · simp at h

theorem anchoredOne_transform {w : Word} (hw : StandardWord w) (hn : 2 ≤ w.length) :
    anchoredOne (invKreweras (simionSchmidt w)) = w.idxOf 1 - w.idxOf 2 - 1 := by
  apply (anchoredOne_inv (ss_standard hw) (by simpa using hn) ?_).trans (ss_gap hw hn)
  intro i j k ij jk hk
  exact VincularSimion.no_triple w ij jk (by simpa using hk)

theorem unrefined : ∀ n : ℕ, distribution n anchoredTwo =
    distribution n (fun w => anchoredOne (invKreweras (simionSchmidt w))) := by
  intro n
  by_cases small : n ≤ 1
  · apply distribution_congr_equiv _ _ _ (Equiv.refl _)
    intro π
    apply small_anchor
    simpa [word] using small
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    rw [left_gap_distribution]
    apply distribution_congr_equiv _ _ _ (Equiv.refl _)
    intro π
    change (word π).idxOf 1 - (word π).idxOf 2 - 1 = anchoredOne (invKreweras (simionSchmidt (word π)))
    let w := word π
    have hw : StandardWord w := by simpa [w, StandardWord, word] using word_perm π
    have length : 2≤w.length := by simp [w]
    exact (anchoredOne_transform hw length).symm

end Vincular

/-- The exact first conjunct of the upstream conjecture. The type guard obtains
its statement from the catalogue declaration. -/
theorem OMA.mo_290487_unrefined : type_of% (@OMA.S_mo_290487.main).1 := Vincular.unrefined
