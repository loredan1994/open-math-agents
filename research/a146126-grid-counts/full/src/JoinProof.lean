import JoinCore
namespace GridJoin
open GridCRTData
set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
theorem same0 : signedTerms 13 = scalarHist (scalarClass 0) := by decide +kernel
#print axioms same0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
theorem same1 : signedTerms 14 = scalarHist (scalarClass 1) := by decide +kernel
#print axioms same1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
theorem same2 : signedTerms 15 = scalarHist (scalarClass 2) := by decide +kernel
#print axioms same2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
theorem same3 : signedTerms 16 = scalarHist (scalarClass 3) := by decide +kernel
#print axioms same3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
theorem same4 : signedTerms 17 = scalarHist (scalarClass 4) := by decide +kernel
#print axioms same4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
theorem same5 : signedTerms 18 = scalarHist (scalarClass 5) := by decide +kernel
#print axioms same5
theorem same (w : Fin 6) : signedTerms (13+w.val) = scalarHist (scalarClass w) := by
  fin_cases w
  · exact same0
  · exact same1
  · exact same2
  · exact same3
  · exact same4
  · exact same5
theorem signed_join (w : Fin 6) (f : Nat → Int) :
    HistFold.eval f (scalarHist (scalarClass w)) =
      2 * (singleAtoms.map (fun a => a.value (13+w.val) f)).sum -
      (pairAtoms.map (fun a => a.value (13+w.val) f)).sum := by
  rw [←same]
  exact signed_eval _ f
#print axioms signed_join
end GridJoin
