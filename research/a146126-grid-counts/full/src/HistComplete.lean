import HistExact
import HistVerified
namespace HardinVerified
open HardinGrow GridPacked GridBoardCoefficient HardinSingle

/-- Exact numerical single-placement histogram of all nine-window signatures, for every width at least thirteen. -/
theorem single_histogram (n : ℕ) (hn : 13 ≤ n) (f : ℕ → ℤ) :
    HistFold.eval f (HistAudit.numericTerms n buckets) = ∑ b ∈ allGood n, f (pack (weight b)) := by
  rw [sound,event_sum n hn,exact_single n hn]

end HardinVerified
#print axioms HardinVerified.single_histogram
