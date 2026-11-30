import Eval

namespace GridEval
def digitValid (s : Nat) : Bool :=
  s < 16^9 && (List.range 9).all fun i => digit s i ≤ 5

def termList (hist : List Term) (s i : Nat) : List Term :=
  hist.filterMap fun t =>
    if fits t.1 s && digit t.1 i != 0 then
      some (s-t.1, (digit t.1 i : Int)*t.2)
    else none

def histProblem (hist : List Term) : Problem where
  valid := digitValid
  divisor := fun s i => if i<9 then 2*digit s i else 0
  terms := termList hist

/-- Each natural stores the weight key in its high bits and a signed coefficient
in the low sixteen bits (least significant bit selects the sign). -/
def unpackHistogram (words : List Nat) : List Term := words.map fun x =>
  let mag : Int := ((x%65536)/2 : Nat)
  (x/65536, if x%2=1 then -mag else mag)

/-- Read a compact sequence of sorted-key increments and pivot indices. Each
nonzero word is a base-128 integer in little-endian seven-bit payload bytes. -/
def decodeBytes : Nat → Nat → List Nat → List Nat
  | _,_,[] => []
  | acc,shift,b::rest =>
    let z := acc + ((b%128) <<< shift)
    if b<128 then z::decodeBytes 0 0 rest else decodeBytes z (shift+7) rest

def chunkBytes (k : Nat) : Nat → List Nat
  | 0 => []
  | t+1 => k%256::chunkBytes (k/256) t

def decodeRows (chunks : List (Nat × Nat)) : List Row :=
  let codes := decodeBytes 0 0 (chunks.flatMap fun (n,x) => chunkBytes x n)
  let rec loop (k : Nat) : List Nat → List Row
    | [] => []
    | z::rest =>
      let s := k+z/9
      (s,z%9)::loop s rest
  loop 0 codes

end GridEval
