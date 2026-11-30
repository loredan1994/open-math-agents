import HistDictionary
import HistPoly

namespace HardinSingle
open HardinGrow GridPacked GridBoardCoefficient
def polyList : List HistFold.Term :=
  HistFold.tally (rows.flatMap fun r => polynomial r.wx r.wy r.keys)

theorem polyList_eval (n : ℕ) (hn : 13 ≤ n) (f : ℕ → ℤ) :
    HistFold.eval (polyFun n f) polyList = HistFold.eval f (signedSingle n) := by
  rw [polyList,signedSingle,HistFold.eval_tally,HistFold.eval_tally]
  simp only [HistFold.eval,List.flatMap_def,List.map_flatten,List.map_map,Function.comp_def,List.sum_flatten]
  congr 1
  apply List.map_congr_left
  intro r _
  exact polynomial_eval r.keys hn r.limited.1 r.limited.2 f

end HardinSingle
#print axioms HardinSingle.polyList_eval
