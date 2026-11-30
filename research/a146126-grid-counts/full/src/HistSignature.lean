import HistQuotient
namespace HardinSingle
open HardinLattice

/-- Pack the 25 geometry signatures for one dictionary entry as nonzero tags plus one. -/
def signature (wx wy : ℕ) (s : Animal) : List ℕ :=
  (samples 13 13 wx).flatMap fun x => (samples 13 13 wy).map fun y =>
    let t := relEntry 13 s (x.1,y.1)
    if t.2=0 then 0 else t.1+1

end HardinSingle
