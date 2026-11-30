import PairHistogram
import HistQuotient

namespace HardinPairMargin
open HardinLattice HardinSingle HardinPairCodes

abbrev ShapeBox := ℕ × ℕ × Animal

def small : List ShapeBox := dictionary.take 8

/-- Shift both templates so that the minimum coordinate of their union is zero in both axes. -/
def profiles (s t : ShapeBox) : List (ℕ × ℕ × Animal × Animal) :=
  if s.2.2.card+t.2.2.card > 5 then [] else
  (((offsets s.2.2 t.2.2).image toLex).sort (· ≤ ·)).map fun ld =>
    let d := ofLex ld
    let low : P := (min 0 d.1, min 0 d.2)
    let hi : P := (max (s.1 : ℤ) (d.1+t.1), max (s.2.1 : ℤ) (d.2+t.2.1))
    ((hi.1-low.1).toNat,(hi.2-low.2).toNat,shift (-low) s.2.2,shift (d-low) t.2.2)

def samplesFor (r : ℕ) (shape : ℕ × ℕ × Animal × Animal) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  let (wx,wy,a,b) := shape
  (List.range 5).flatMap fun i => (List.range 5).filterMap fun j => do
    let x := ((samples r r wx).getD i (0,0)).1
    let y := ((samples r r wy).getD j (0,0)).1
    let u := relEntry r a (x,y)
    let v := relEntry r b (x,y)
    if u.2 = 0 ∨ v.2 = 0 then none else some (u.1+v.1,wx,wy,i,j)

def allSamples := small.flatMap fun s => small.flatMap fun t =>
  (profiles s t).flatMap (samplesFor 13)

def quick (n : ℕ) (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : List HistFold.Term :=
  HistFold.tally (rows.map fun (w,wx,wy,i,j) =>
    (w, ((if i=2 then n-wx-4 else 1) * (if j=2 then n-wy-4 else 1) : ℕ)))
end HardinPairMargin
