import JoinGeometry
import SixGridBridge
import paircert.Actual
import paircert.Literal

namespace HardinSixGrids
open GridCRTData GridJoin HardinPairEvent
open HardinSingle GridPacked GridBoardCoefficient

theorem signed_geometry_of_join (joined : ∀ (w : Fin 6) (f : Nat → Int),
    HistFold.eval f (scalarHist (scalarClass w)) =
      2 * (singleAtoms.map (fun a => a.value (13+w.val) f)).sum -
      (pairAtoms.map (fun a => a.value (13+w.val) f)).sum) (w : Fin 6) :
    HardinHistogram.Represents (13+w.val) (scalarHist (scalarClass w)) := by
  let n := 13+w.val
  have hn : 13 ≤ n := Nat.le_add_right .. 
  intro f
  change HistFold.eval f (scalarHist (scalarClass w)) = _
  rw [joined w f,single_eval n hn f,atom_eval_buckets merged pairAtoms merged_data n f,
      numeric n f,actual hn f]
  simp only [key_eq,pack_add,n]

end HardinSixGrids

#print axioms HardinSixGrids.signed_geometry_of_join
