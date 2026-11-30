import AllLower
import CompactUpper
import ExactAssembly
namespace Reachable.Natural.Cert
open OMA.S_oeis_a288760
theorem fifth_input : Reps ((List.range 37761).map readFrac) (S 5) :=
  (combine_fifth Small.upper5 reachable5).1
theorem fifth : a 5 = 37761 := (combine_fifth Small.upper5 reachable5).2
end Reachable.Natural.Cert
#print axioms Reachable.Natural.Cert.fifth_input
#print axioms Reachable.Natural.Cert.fifth
