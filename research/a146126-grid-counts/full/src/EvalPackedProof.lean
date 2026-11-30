import EvalIndex
import EvalPacked

namespace GridEval
def packedHist (h n : Nat) : Array Term := Array.ofFn fun j : Fin n => unpackTerm (lane h 52 j)
def packedMasks (m n : Nat) : Array Nat := Array.ofFn fun j : Fin 63 => lane m n j

@[simp] theorem packedHist_size (h n : Nat) : (packedHist h n).size = n := by simp [packedHist]

theorem packedHist_at (h n k : Nat) (hk : k<n) :
    (packedHist h n)[k]! = unpackTerm (lane h 52 k) := by
  simp [packedHist,getElem!_pos, hk]
theorem packedMasks_at (m n k : Nat) (hk : k<63) :
    (packedMasks m n)[k]! = lane m n k := by
  simp [packedMasks,getElem!_pos, hk]

private theorem and_fold_eq (u v : Nat → Nat) (js : List Nat) (acc : Nat) (eq : ∀ j ∈ js,u j = v j) :
    js.foldl (fun x j => x &&& u j) acc = js.foldl (fun x j => x &&& v j) acc := by
  induction js generalizing acc with
  | nil => rfl
  | cons j js ih =>
    simp only [List.foldl_cons,eq j (by simp)]
    exact ih _ fun k hk => eq k (by simp [hk])

set_option maxHeartbeats 1700000 in
theorem packed_perm (h m n s i : Nat)
    (hm : ∀ j<63, lane m n j = mkIndexMask (packedHist h n) j)
    (hi : i<9) (hs : ∀ j<9, digit s j ≤ 5)
    (fit : ∀ t ∈ (packedHist h n).toList, fits t.1 s = true ↔ ∀ j<9,digit t.1 j ≤ digit s j) :
    (packedTerms h m n s i).Perm (termList (packedHist h n).toList s i) := by
  let H := packedHist h n
  let M := packedMasks m n
  have eqM (j : Nat) (hj : j<63) : M[j]! = mkIndexMask H j :=
    (packedMasks_at _ _ _ hj).trans (hm j hj)
  have base : M[54+i]! = lane m n (54+i) := packedMasks_at _ _ _ (by omega)
  have bEq : candidateBits M s i =
      (List.range 9).foldl (fun x j => x &&& lane m n (6*j+digit s j)) (lane m n (54+i)) := by
    unfold candidateBits
    rw [base]
    apply and_fold_eq
    intro j hj
    have h9 := List.mem_range.mp hj
    have hd := hs j h9
    exact packedMasks_at _ _ _ (by omega)
  have upper : candidateBits M s i < 2^n := by
    by_cases z : candidateBits M s i = 0
    · simp [z]
    · apply (Nat.log2_lt z).mp
      have ke := Nat.testBit_log2 z
      have good := (candidate_test eqM s i hi hs _).mp ke
      exact lt_of_lt_of_eq good.1 (packedHist_size _ _)
  refine List.Perm.trans (l₂:=indexedTerms H M s i) (List.Perm.of_eq ?_) (indexed_perm _ _ eqM s i hi hs fit)
  unfold packedTerms indexedTerms
  change List.map _ (bitKeys n _) = List.map _ (bitKeys H.size _)
  rw [←bEq,show H.size=n from packedHist_size _ _]
  apply List.map_congr_left
  intro k hk
  have hit := (bitKeys_mem n _ k upper).mp hk
  have lim := ((candidate_test eqM s i hi hs k).mp hit).1
  rw [show H[k]! = _ from packedHist_at h n k (by simpa [H] using lim)]

#print axioms packed_perm
end GridEval
