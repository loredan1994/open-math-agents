import EvalCRT

namespace GridEval

def classTermList (histKey histClass masks n : Nat) (cls : Nat → Int) (s i : Nat) : List Term :=
  let b (k : Nat) := lane masks n k
  let picked := (List.range 9).foldl (fun x j => x &&& b (6*j+digit s j)) (b (54+i))
  (bitKeys n picked).map fun j =>
    let w := lane histKey 36 j
    (s-w,(digit w i : Int)*cls (lane histClass 6 j))

def classProblem (histKey histClass masks n : Nat) (cls : Nat → Int) : Problem :=
  {histProblem [] with terms:=classTermList histKey histClass masks n cls}

end GridEval
