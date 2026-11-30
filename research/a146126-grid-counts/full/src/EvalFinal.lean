import EvalFinalCore
import EvalD4

namespace GridCRTData
open GridEval

theorem certificate (w : Fin 6) (V : Nat → Int)
    (hv : satisfies (histProblem (scalarHist (scalarClass w))) V)
    (lo : 0 ≤ V 0x555555555) (upper : V 0x555555555 ≤ 2^324) :
    V 0x555555555 = expected w := by
  apply final_of_invariant w V hv _ lo upper
  intro g s hs
  let a : Fin 8 := ⟨g%8,Nat.mod_lt _ (by decide)⟩
  have eq : orient a s = orient g s := by
    change orient (g%8) s = orient g s
    unfold orient
    rw [Nat.mod_mod]
  rw [←eq]
  exact orient_invariant _ V hv a (GridD4.perm a) (GridD4.high a)
    (GridD4.digit_orient a) hs

#print axioms certificate
end GridCRTData
