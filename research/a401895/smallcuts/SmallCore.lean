import DeepComplete
import TilingWords

namespace ReversalSixes.SmallCuts

def headEnds (h : Deep.Head) : Ends := ⟨h.x,h.y,h.revX,h.revY⟩

def IsPurePair (e : Ends) : Prop :=
    (e.x%1000000,e.y%1000000) ∈ ([(0,858000),(777000,0)] : List (ℕ × ℕ))

def isExceptional (e : Ends) : Bool :=
  (e.x%1000000 != 0 || e.y%1000000 != 858000) &&
  (e.x%1000000 != 777000 || e.y%1000000 != 0)

def choices (cut B : ℕ) (e : Ends) : List Ends :=
  let carry := (3*e.revX*e.revY+2)/B
  let target := 2*(10*B)^2
  (List.range 10).filterMap fun i =>
    let j := (9*(carry+4*i))%10
    let f := appendDigits e B i j
    if 3*f.x*f.y < target && target ≤ 3*(f.x+1)*(f.y+1) &&
       (B != cut || isExceptional f)
    then some f else none

def search (cut : ℕ) : ℕ → ℕ → Ends → Bool
  | 0,_,_ => true
  | k+1,B,e => (choices cut B e).any (search cut k (10*B))

def clear (r : ℕ) (h : Deep.Head) : Bool :=
  let P := 10^(6*r)
  (3*h.revX*h.revY+2 != 2*P) || !(search (P*100000) (302-6*r) P (headEnds h))

end ReversalSixes.SmallCuts
