import HistData
namespace HardinSingle
open HardinLattice

/-- A representative at width r and its number of realizations at width n. -/
def samples (n r w : ℕ) : List (ℕ × ℕ) :=
  [(0,1),(1,1),(2,n-w-4),(r-w-2,1),(r-w-1,1)]

def sampleHist (n r wx wy : ℕ) (s : Animal) : List HistFold.Term :=
  (samples n r wx).flatMap fun x => (samples n r wy).map fun y =>
    let t := relEntry r s (x.1,y.1)
    (t.1,(x.2*y.2 : ℕ) * t.2)

def quick (n : ℕ) : List HistFold.Term :=
  HistFold.tally (dictionary.flatMap fun (wx,wy,s) => sampleHist n 13 wx wy s)

end HardinSingle
