import EvalMasks

namespace GridEval
def bitsOf (f : Nat → Bool) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,k => Nat.bit (f k) (bitsOf f n (k+1))

theorem bitsOf_test (f : Nat → Bool) (n k j : Nat) :
    (bitsOf f n k).testBit j = (decide (j<n) && f (k+j)) := by
  induction n generalizing k j with
  | zero => simp [bitsOf]
  | succ n ih =>
    cases j with
    | zero => simp [bitsOf]
    | succ j =>
      rw [bitsOf,Nat.testBit_bit_succ,ih]
      rw [show k + 1 + j = k + (j + 1) by omega]
      simp

def mkIndexMask (hist : Array Term) (slot : Nat) : Nat :=
  bitsOf (fun k => if slot<54 then decide (digit hist[k]!.1 (slot/6) ≤ slot%6)
                    else digit hist[k]!.1 (slot-54) != 0) hist.size 0

theorem bits_bounded (f : Nat → Bool) (n k : Nat) : bitsOf f n k < 2^n := by
  induction n generalizing k with
  | zero => simp [bitsOf]
  | succ n ih =>
    simp only [bitsOf,Nat.pow_succ]
    have bound := ih (k+1)
    cases h : f k <;> simp [Nat.bit] <;> omega

theorem fold_and_test (js : List Nat) (f : Nat → Nat) (init k : Nat) :
    (js.foldl (fun x j => x &&& f j) init).testBit k =
    (init.testBit k && js.all fun j => (f j).testBit k) := by
  induction js generalizing init with
  | nil => simp
  | cons j js ih => simp [ih,Nat.testBit_and,Bool.and_assoc]

theorem candidate_test {hist : Array Term} {masks : Array Nat}
    (m : ∀ j<63, masks[j]! = mkIndexMask hist j) (s i : Nat)
    (hi : i<9) (hs : ∀ j<9,digit s j ≤ 5) (k : Nat) :
    (candidateBits masks s i).testBit k = true ↔
    k<hist.size ∧ digit hist[k]!.1 i ≠ 0 ∧
    ∀ j<9, digit hist[k]!.1 j ≤ digit s j := by
  unfold candidateBits
  rw [fold_and_test,m _ (by omega),mkIndexMask,bitsOf_test]
  have atj (j : Nat) (hj : j<9) :
      (masks[6*j+digit s j]!).testBit k = true ↔ k<hist.size ∧ digit hist[k]!.1 j ≤ digit s j := by
    have hd := hs j hj
    rw [m _ (by omega),mkIndexMask,bitsOf_test]
    have hlt : 6*j+digit s j<54 := by omega
    have hdiv : (6*j+digit s j)/6=j := by omega
    have hmod : (6*j+digit s j)%6=digit s j := by omega
    simp [hlt,hdiv,hmod]
  simp only [Nat.not_lt.mpr (show 54≤54+i by omega), ↓reduceIte, Nat.add_sub_cancel_left,
    Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨hk,hp⟩,h⟩
    exact ⟨hk,hp,fun j hj => ((atj j hj).mp (h j hj)).2⟩
  · rintro ⟨hk,hp,h⟩
    exact ⟨⟨hk,hp⟩,fun j hj => (atj j hj).mpr ⟨hk,h j hj⟩⟩

end GridEval
