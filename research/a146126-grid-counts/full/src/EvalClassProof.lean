import EvalClass
import EvalPackedProof

namespace GridEval

def classArray (keys ids n : Nat) (f : Nat → Int) : Array Term :=
  Array.ofFn fun j : Fin n => (lane keys 36 j,f (lane ids 6 j))
def maskFor (keys n slot : Nat) : Nat :=
  bitsOf (fun k => if slot<54 then decide (digit (lane keys 36 k) (slot/6) ≤ slot%6)
                    else digit (lane keys 36 k) (slot-54) != 0) n 0

@[simp] theorem class_size (keys ids n) (f : Nat → Int) : (classArray keys ids n f).size = n := by simp [classArray]
theorem class_get {keys ids n} {f : Nat → Int} {j : Nat} (hj : j < n) :
    (classArray keys ids n f)[j]! = (lane keys 36 j, f (lane ids 6 j)) := by
  simp [classArray,getElem!_pos,hj]

theorem class_mask {keys ids n} {f : Nat → Int} (s : Nat) :
    mkIndexMask (classArray keys ids n f) s = maskFor keys n s := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [mkIndexMask,maskFor,bitsOf_test,class_size,Nat.zero_add]
  by_cases h : k<n
  · rw [class_get (keys:=keys) (ids:=ids) (f:=f) h]
  · simp [h]

theorem class_perm {keys ids masks n s i} {f : Nat → Int}
    (hm : ∀ j<63, lane masks n j = maskFor keys n j)
    (hi : i<9) (hs : ∀ j<9, digit s j ≤ 5)
    (fit : ∀ t ∈ (classArray keys ids n f).toList, fits t.1 s = true ↔ ∀ j<9,digit t.1 j ≤ digit s j) :
    (classTermList keys ids masks n f s i).Perm (termList (classArray keys ids n f).toList s i) := by
  let H := classArray keys ids n f
  let M := packedMasks masks n
  have eqM (j : Nat) (hj : j<63) : M[j]! = mkIndexMask H j :=
    (packedMasks_at _ _ _ hj).trans ((hm j hj).trans (class_mask j).symm)
  have base : M[54+i]! = lane masks n (54+i) := packedMasks_at _ _ _ (by omega)
  have fold (u v : Nat → Nat) (js : List Nat) (acc : Nat) (eq : ∀ j ∈ js,u j = v j) :
      js.foldl (fun x j => x &&& u j) acc = js.foldl (fun x j => x &&& v j) acc := by
    induction js generalizing acc with
    | nil => rfl
    | cons j js ih =>
      simp only [List.foldl_cons,eq j (by simp)]
      exact ih _ fun k hk => eq k (by simp [hk])
  have bEq : candidateBits M s i =
      (List.range 9).foldl (fun x j => x &&& lane masks n (6*j+digit s j)) (lane masks n (54+i)) := by
    unfold candidateBits
    rw [base]
    apply fold
    intro j hj
    have h9 := List.mem_range.mp hj
    have hd := hs j h9
    exact packedMasks_at _ _ _ (by omega)
  have upper : candidateBits M s i < 2^n := by
    by_cases z : candidateBits M s i = 0
    · simp [z]
    · apply (Nat.log2_lt z).mp
      have good := (candidate_test eqM s i hi hs _).mp (Nat.testBit_log2 z)
      exact lt_of_lt_of_eq good.1 (class_size _ _ _ _)
  refine List.Perm.trans (l₂:=indexedTerms H M s i) (List.Perm.of_eq ?_) (indexed_perm _ _ eqM s i hi hs fit)
  unfold classTermList indexedTerms
  change List.map _ (bitKeys n _) = List.map _ (bitKeys H.size _)
  rw [←bEq,show H.size=n from class_size _ _ _ _]
  apply List.map_congr_left
  intro k hk
  have hit := (bitKeys_mem n _ k upper).mp hk
  have lim := ((candidate_test eqM s i hi hs k).mp hit).1
  rw [show H[k]! = _ from class_get (keys:=keys) (ids:=ids) (f:=f) (by simpa [H] using lim)]

#print axioms class_perm
end GridEval
