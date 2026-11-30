import EvalMasks

namespace GridEval

def lane (value width i : Nat) : Nat := (value >>> (width*i)) % (2^width)
def unpackTerm (x : Nat) : Term :=
  let mag : Int := ((x%65536)/2 : Nat)
  (x/65536, if x%2=1 then -mag else mag)

def packedTerms (h mask : Nat) (size s i : Nat) : List Term :=
  let m (k : Nat) := lane mask size k
  let b := (List.range 9).foldl (fun x j => x &&& m (6*j+digit s j)) (m (54+i))
  (bitKeys size b).map fun k =>
    let t:=unpackTerm (lane h 52 k)
    (s-t.1,(digit t.1 i : Int)*t.2)

def packedProblem (h mask size : Nat) : Problem :=
  {histProblem [] with terms := packedTerms h mask size}

end GridEval
