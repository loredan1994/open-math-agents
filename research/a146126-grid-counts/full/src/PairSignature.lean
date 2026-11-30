import PairSampleSum

namespace HardinPairMargin
open HardinSingle HardinLattice

def signature (w h : ℕ) (a b : Animal) : List ℕ :=
  (samples 13 13 w).flatMap fun x => (samples 13 13 h).map fun y =>
    let u := relEntry 13 a (x.1,y.1)
    let v := relEntry 13 b (x.1,y.1)
    if u.2 = 0 ∨ v.2 = 0 then 0 else u.1+v.1+1

structure PairRow where
  w : ℕ
  h : ℕ
  a : Animal
  b : Animal
  keys : List ℕ
  checked : signature w h a b = keys
  box : exactBox (a ∪ b) w h
  fits : w+5 ≤ 13 ∧ h+5 ≤ 13
end HardinPairMargin
