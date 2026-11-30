import HistDictionary
import HistRowBridge
import HistCoverJoin
namespace HardinSingle
open HardinGrow GridPacked GridBoardCoefficient
theorem exact_single (n : ℕ) (hn : 13 ≤ n) (f : ℕ → ℤ) :
    HistFold.eval f (signedSingle n) = ∑ b ∈ allGood n, f (pack (weight b)) :=
  eval_data_of_dictionary n hn f row_nodup (row_tree.trans HardinShapeCert.tree_eq)
end HardinSingle
#print axioms HardinSingle.exact_single
