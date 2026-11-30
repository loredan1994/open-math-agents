import HistComplete
import HistCompactBridge

namespace HardinSingleTable
open HardinGrow GridPacked GridBoardCoefficient

theorem exact (n : ℕ) (hn : 13 ≤ n) (f : ℕ → ℤ) :
    HistFold.eval f (table n) = ∑ b ∈ allGood n, f (pack (weight b)) :=
  (HardinVerified.table_eval n f).trans (HardinVerified.single_histogram n hn f)

end HardinSingleTable
#print axioms HardinVerified.atoms
#print axioms HardinSingleTable.exact
