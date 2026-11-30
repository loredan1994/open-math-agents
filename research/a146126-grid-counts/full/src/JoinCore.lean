import EvalInvariant
import HistCompactData
import JoinPairData

namespace GridJoin
open HistAudit

def singleAtoms := HardinSingleTable.ignored :: HardinSingleTable.data

def atomTerm (n : Nat) (a : Atom) : HistFold.Term :=
  if a.tag=0 then (0,0) else
    let d := n-13
    (a.tag-1,((a.base+a.linear*d+a.square*d*d : Nat) : Int))

def emit (k : Nat) (v : Int) (tail : List HistFold.Term) :=
  if v=0 then tail else (k,v)::tail

def merge : Nat → List HistFold.Term → List HistFold.Term → List HistFold.Term
  | 0,xs,ys => xs++ys
  | _+1,[],ys => ys.filter (fun t => t.2 != 0)
  | _+1,xs,[] => xs.filter (fun t => t.2 != 0)
  | n+1,x::xs,y::ys =>
    if x.1 < y.1 then emit x.1 x.2 (merge n xs (y::ys))
    else if x.1 = y.1 then emit y.1 (x.2+y.2) (merge n xs ys)
    else emit y.1 y.2 (merge n (x::xs) ys)

theorem eval_emit (k : Nat) (v : Int) (tail : List HistFold.Term) (f : Nat → Int) :
    HistFold.eval f (emit k v tail) = v*f k+HistFold.eval f tail := by
  by_cases h : v=0 <;> simp [emit,h,HistFold.eval]

theorem eval_merge (limit : Nat) (xs ys : List HistFold.Term) (f : Nat → Int) :
    HistFold.eval f (merge limit xs ys) = HistFold.eval f xs + HistFold.eval f ys := by
  induction limit generalizing xs ys with
  | zero => simp [merge,HistFold.eval]
  | succ limit ih =>
    cases xs with
    | nil => simpa [merge,HistFold.eval] using HistFold.eval_trim f ys
    | cons x xs =>
      cases ys with
      | nil => simpa [merge,HistFold.eval] using HistFold.eval_trim f (x::xs)
      | cons y ys =>
        have consV (a : HistFold.Term) (ls : List HistFold.Term) :
          HistFold.eval f (a::ls) = a.2*f a.1+HistFold.eval f ls := rfl
        simp only [merge]
        split
        · rw [eval_emit,ih,consV x]; abel
        · split
          next eq => rw [eval_emit,ih,consV x,consV y,eq,add_mul]; abel
          next => rw [eval_emit,ih,consV y]; abel

def signedTerms (n : Nat) : List HistFold.Term :=
  merge 3600 (singleAtoms.map (fun a =>
    let t := atomTerm n a; (t.1,2*t.2)))
    (pairAtoms.map (fun a => let t := atomTerm n a; (t.1,-t.2)))

theorem eval_atom (n : Nat) (a : Atom) (f : Nat → Int) :
    (atomTerm n a).2 * f (atomTerm n a).1 = a.value n f := by
  by_cases h : a.tag=0 <;> simp [Atom.value,atomTerm,h]

theorem eval_scaled (xs : List Atom) (n : Nat) (m : Int) (f : Nat → Int) :
    HistFold.eval f (xs.map (fun a => let t := atomTerm n a; (t.1,m*t.2))) =
    m * (xs.map (fun a => a.value n f)).sum := by
  induction xs with
  | nil => simp [HistFold.eval]
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons]
    change (m*(atomTerm n a).2)*f (atomTerm n a).1 + _ = _
    rw [mul_assoc,eval_atom,mul_add]
    exact congrArg (fun x => m*(a.value n f)+x) ih

theorem signed_eval (n : Nat) (f : Nat → Int) :
    HistFold.eval f (signedTerms n) =
      2 * (singleAtoms.map (fun a => a.value n f)).sum -
      (pairAtoms.map (fun a => a.value n f)).sum := by
  rw [signedTerms,eval_merge]
  rw [eval_scaled singleAtoms n 2 f]
  have neg := eval_scaled pairAtoms n (-1) f
  simpa only [neg_one_mul,sub_eq_add_neg] using congrArg (fun x => 2 * (singleAtoms.map (fun a => a.value n f)).sum + x) neg

end GridJoin
