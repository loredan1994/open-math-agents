import Mathlib

/-! Sorting and compressing signed, integer-weighted histogram entries without changing any linear statistic. -/
namespace HistFold
abbrev Term := Nat × Int

def eval (f : Nat → Int) (xs : List Term) : Int := (xs.map fun t => t.2*f t.1).sum

def combine (a : Term) : List Term → List Term
  | [] => [a]
  | b::bs => if a.1=b.1 then (a.1,a.2+b.2)::bs else a::b::bs

theorem eval_combine (f : Nat → Int) (a : Term) (bs : List Term) :
  eval f (combine a bs) = a.2*f a.1 + eval f bs := by
  cases bs with
  | nil => simp [eval,combine]
  | cons b bs =>
    by_cases e : a.1=b.1
    · simp [eval,combine,e,add_mul,add_assoc]
    · simp [eval,combine,e,add_assoc]

def tally (xs : List Term) : List Term :=
  (((xs.mergeSort fun x y => decide (x.1 ≤ y.1)).foldr combine [])).filter (fun x => x.2 != 0)

theorem eval_trim (f : Nat → Int) (xs : List Term) :
    eval f (xs.filter (fun x => x.2 != 0)) = eval f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.2 = 0
    · simpa [List.filter_cons,h,eval] using ih
    · simp [List.filter_cons,h,eval] at ih ⊢
      exact ih

theorem eval_fold (f : Nat → Int) (xs : List Term) : eval f (xs.foldr combine []) = eval f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change eval f (combine x (xs.foldr combine [])) = x.2*f x.1 + eval f xs
    rw [eval_combine,ih]

theorem eval_tally (xs : List Term) (f : Nat → Int) : eval f (tally xs) = eval f xs := by
  rw [tally,eval_trim,eval_fold]
  exact ((List.mergeSort_perm xs _).map _).sum_eq

theorem eval_append (f : Nat → Int) (xs ys : List Term) :
    eval f (xs++ys) = eval f xs + eval f ys := by simp [eval]

def scale (c : Int) (xs : List Term) : List Term := xs.map fun x => (x.1,c*x.2)

theorem eval_scale (f : Nat → Int) (xs : List Term) (c : Int) :
    eval f (scale c xs) = c * eval f xs := by
  induction xs with
  | nil => simp [eval,scale]
  | cons x xs ih =>
    change (c*x.2)*f x.1 + eval f (scale c xs) = c*(x.2*f x.1 + eval f xs)
    rw [ih,mul_add,mul_assoc]

end HistFold
#print axioms HistFold.eval_tally
