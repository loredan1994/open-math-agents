import Right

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
