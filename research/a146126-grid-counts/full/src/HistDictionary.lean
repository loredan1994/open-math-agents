import HistRows
import HistFromTags

namespace HardinSingle
open Finset HardinLattice HardinGrow GridPacked GridBoardCoefficient

def signedSingle (n : ℕ) : List HistFold.Term :=
  HistFold.tally (rows.flatMap fun r => fromTags n r.wx r.wy r.keys)

theorem eval_data (n : ℕ) (hn : 13 ≤ n) (f : ℕ → ℤ) : HistFold.eval f (signedSingle n) =
    (rows.map fun r => HistFold.eval f (shapeHist n r.shape)).sum := by
  rw [signedSingle,HistFold.eval_tally]
  simp only [HistFold.eval,List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro r _
  have x := r.limited.1
  have y := r.limited.2
  change HistFold.eval f (fromTags n r.wx r.wy r.keys) = HistFold.eval f (shapeHist n r.shape)
  rw [←r.certified,fromTags_correct]
  exact sample_correct n 13 r.wx r.wy r.shape r.box (by omega) (by omega) x y f

theorem eval_data_of_dictionary (n : ℕ) (hn : 13 ≤ n) (f : ℕ → ℤ)
    (nd : (rows.map SignatureRow.shape).Nodup) (same : (rows.map SignatureRow.shape).toFinset = templates) :
    HistFold.eval f (signedSingle n) = ∑ b ∈ allGood n, f (pack (weight b)) := by
  rw [eval_data n hn f, ←sum_shapeHist (by omega : 2 ≤ n) f,←same]
  rw [List.sum_toFinset _ nd]
  rw [List.map_map]
  rfl

end HardinSingle
#print axioms HardinSingle.eval_data_of_dictionary
