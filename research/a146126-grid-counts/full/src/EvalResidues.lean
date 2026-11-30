import EvalClassProof
import EvalCRT

namespace GridEval
def tagged (key ids n : Nat) : List (Nat × Nat) :=
  (List.range n).map fun j => (lane key 36 j,lane ids 6 j)

def weights (xs : List (Nat × Nat)) (f : Nat → Int) : List Term := xs.map fun t => (t.1,f t.2)

theorem tagged_array (key ids n : Nat) (f : Nat → Int) :
    weights (tagged key ids n) f = (classArray key ids n f).toList := by
  rw [←list_hist_range]
  simp only [tagged,weights,List.map_map,class_size]
  apply List.map_congr_left
  intro a ha
  exact (class_get (f:=f) (List.mem_range.mp ha)).symm

theorem weight_sum_mod (xs : List (Nat × Nat)) (f g : Nat → Int) (p : Int) (s i : Nat)
    (v : Nat → Int) (agree : ∀ x∈xs, f x.2 ≡ g x.2 [ZMOD p]) :
    ((termList (weights xs f) s i).map fun t => t.2 * v t.1).sum ≡
    ((termList (weights xs g) s i).map fun t => t.2 * v t.1).sum [ZMOD p] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y hy => agree y (by simp [hy]))
    have c := agree x (by simp)
    have wrel := (c.mul_left (digit x.1 i : Int)).mul_right (v (s-x.1))
    cases flag : (fits x.1 s && digit x.1 i != 0)
    · simpa only [weights,termList,List.map_cons,List.filterMap_cons,flag,Bool.false_eq_true,if_false] using tail
    · simpa only [weights,termList,List.map_cons,List.filterMap_cons,flag,if_true,List.sum_cons] using wrel.add tail

theorem class_modSatisfies (keys ids masks n : Nat) (F f : Nat → Int) (p : Int) (V : Nat → Int)
    (hv : satisfies (histProblem (classArray keys ids n f).toList) V)
    (mask : ∀ j<63,lane masks n j = maskFor keys n j)
    (agree : ∀ a ∈ tagged keys ids n, f a.2 ≡ F a.2 [ZMOD p])
    (fitting : ∀ s, digitValid s = true → ∀ t ∈ (classArray keys ids n F).toList,
      fits t.1 s = true ↔ ∀ j<9,digit t.1 j ≤ digit s j) :
    modSatisfies p (classProblem keys ids masks n F) V := by
  constructor
  · rw [hv.1]
  · intro s i hs di
    have hvld : digitValid s = true := hs
    have dig : ∀ j<9, digit s j ≤ 5 := by
      simpa [digitValid] using ((Bool.and_eq_true_iff.mp hvld).2)
    have hi : i<9 := by
      by_contra! h
      change 0 < (if i < 9 then 2*digit s i else 0) at di
      simp [Nat.not_lt.mpr h] at di
    have exactEq := hv.2 s i hs di
    have perm := class_perm (keys:=keys) (ids:=ids) (masks:=masks) (n:=n)
      (f:=F) mask hi dig (fitting s hvld)
    have rhs := (perm.map (fun (t : Term) => t.2*V t.1)).sum_eq
    have mod := weight_sum_mod (tagged keys ids n) f F p s i V agree
    rw [tagged_array,tagged_array] at mod
    change ((histProblem (classArray keys ids n f).toList).divisor s i : Int) * V s ≡
      ((classTermList keys ids masks n F s i).map fun t => t.2*V t.1).sum [ZMOD p]
    rw [exactEq,rhs]
    exact mod

#print axioms class_modSatisfies
end GridEval
