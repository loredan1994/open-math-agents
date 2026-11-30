import EvalHistogram

namespace GridEval
def bitKeys : Nat → Nat → List Nat
  | 0,_ => []
  | b+1,x => if x=0 then [] else
        x.log2 :: bitKeys b (x % (2^x.log2))

theorem bitKeys_mem (fuel x i : Nat) (bound : x < 2^fuel) :
    i ∈ bitKeys fuel x ↔ x.testBit i = true := by
  induction fuel generalizing x with
  | zero =>
    have : x=0 := by simp at bound; omega
    simp [this,bitKeys]
  | succ f ih =>
    by_cases h : x=0
    · simp [h,bitKeys]
    · have logBound : x.log2 < f+1 := (Nat.log2_lt h).2 bound
      have modBound : x % 2^x.log2 < 2^f := lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
        (Nat.pow_le_pow_right (by decide) (by omega))
      rw [bitKeys,if_neg h,List.mem_cons,ih _ modBound,Nat.testBit_mod_two_pow]
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      by_cases hi : i = x.log2
      · subst i
        simp [Nat.testBit_log2 h]
      · by_cases hl : i < x.log2
        · simp [hi,hl]
        · have hx : x < 2^i := (Nat.log2_lt h).1 (by omega)
          simp [hi,hl,Nat.testBit_lt_two_pow hx]

theorem bitKeys_nodup (fuel x : Nat) (bound : x < 2^fuel) : (bitKeys fuel x).Nodup := by
  induction fuel generalizing x with
  | zero => simp [bitKeys]
  | succ f ih =>
    by_cases h : x=0
    · simp [bitKeys,h]
    · have logBound : x.log2 < f+1 := (Nat.log2_lt h).2 bound
      have modBound : x % 2^x.log2 < 2^f := lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
        (Nat.pow_le_pow_right (by decide) (by omega))
      rw [bitKeys,if_neg h,List.nodup_cons,bitKeys_mem _ _ _ modBound,Nat.testBit_mod_two_pow]
      simp [ih _ modBound]

/-- Masks are indexed by 6*i+d: entries whose i-th digit is at most d.
The last nine entries are masks of strictly positive i-th digit. -/
def candidateBits (masks : Array Nat) (s i : Nat) : Nat :=
  (List.range 9).foldl (fun x j => x &&& masks[6*j+digit s j]!) masks[54+i]!

def indexedTerms (hist : Array Term) (masks : Array Nat) (s i : Nat) : List Term :=
  (bitKeys hist.size (candidateBits masks s i)).map fun k =>
    let t := hist[k]!
    (s-t.1, (digit t.1 i : Int)*t.2)

def indexedProblem (hist : Array Term) (masks : Array Nat) : Problem :=
  {histProblem [] with terms := indexedTerms hist masks}

end GridEval
