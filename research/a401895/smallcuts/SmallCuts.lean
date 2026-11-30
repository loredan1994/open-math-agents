import SmallWord
import SmallCert0
import SmallCert1
import SmallCert2
import SmallCert3
import SmallCert4
import SmallCert5
import SmallCert6

namespace ReversalSixes.SmallCuts

private theorem catalog {k : ℕ} (bound : k < 26) :
    (Deep.heads k).all (clear (k+3)) = true := by
  interval_cases k
  · exact clear3
  · exact clear4
  · exact clear5
  · exact clear6
  · exact clear7
  · exact clear8
  · exact clear9
  · exact clear10
  · exact clear11
  · exact clear12
  · exact clear13
  · exact clear14
  · exact clear15
  · exact clear16
  · exact clear17
  · exact clear18
  · exact clear19
  · exact clear20
  · exact clear21
  · exact clear22
  · exact clear23
  · exact clear24
  · exact clear25
  · exact clear26
  · exact clear27
  · exact clear28

/-- For the first 18-digit seed, a complete pure cut of 3 through 28 blocks
must extend by exactly one of the two allowed nonzero block pairs.
The finest exact search needs just 302 digits of the full word. -/
theorem pure_after_small_complete {s : List ℕ} {r : ℕ} {h : Deep.Head}
    (rlo : 3 ≤ r) (rhi : r<29) (length : 302 ≤ s.length)
    (small : ∀ d∈s, d<10) (eqn : 3*high s*low s+2=2*10^(2*s.length))
    (pureCut : Deep.Pure (r-3) h)
    (fullLow : 3*h.revX*h.revY+2=2*10^(6*r))
    (wordCut : digitsAt s s.reverse (6*r)=headEnds h) :
    IsPurePair (digitsAt s s.reverse (6*r+6)) := by
  by_contra defect
  have cat := catalog (k:=r-3) (by omega)
  rw [Nat.sub_add_cancel rlo] at cat
  have hclear := List.all_eq_true.mp cat h (Deep.pure_mem pureCut)
  have hno : search (10^(6*r)*100000) (302-6*r) (10^(6*r)) (headEnds h)=false := by
    simpa [clear,fullLow] using hclear
  have low := seed_suffixes pureCut
  have good := solution_search small eqn (j:=6*r) (t:=302-6*r) (by omega) (by omega)
    (by rw [wordCut]; exact low.1) (by rw [wordCut]; exact low.2) defect
  rw [wordCut,hno] at good
  contradiction

end ReversalSixes.SmallCuts
#print axioms ReversalSixes.SmallCuts.pure_after_small_complete
