import PairSum
import HistSingle

namespace HardinPairHistogram
open HardinPairCodes HardinLattice HardinGrow GridBoardCoefficient GridPacked Finset

def unitKey {n} (z v : Code n) := HardinSingle.key (draw z) + HardinSingle.key (draw v)

def keys (n : ℕ) : List ℕ :=
  ((smallCodes n).val.bind (fun z => (partnerCodes z).val.map (unitKey z))).sort (· ≤ ·)

def histogram (n : ℕ) : List HistFold.Term := HistFold.tally ((keys n).map fun k => (k,1))

theorem eval_histogram {n} (hn : 2 ≤ n) (f : ℕ → ℤ) :
    HistFold.eval f (histogram n) =
      ∑ a ∈ HardinGrow.allGood n, ∑ b ∈ nearbyPartners a, f (pack (weight a+weight b)) := by
  rw [histogram,HistFold.eval_tally,allPairsSum hn]
  unfold HistFold.eval
  simp only [List.map_map,Function.comp_def,one_mul]
  have mult : (((keys n).map f) : Multiset ℤ) =
      (smallCodes n).val.bind (fun z => (partnerCodes z).val.map (fun v => f (unitKey z v))) := by
    rw [←Multiset.map_coe,keys,Multiset.sort_eq,Multiset.map_bind]
    simp only [Multiset.map_map,Function.comp_def]
  have h := congrArg Multiset.sum mult
  rw [Multiset.sum_coe,Multiset.sum_bind] at h
  change _ = ∑ z ∈ smallCodes n, ∑ v ∈ partnerCodes z, f (unitKey z v) at h
  simpa only [unitKey,HardinSingle.key_eq,pack_add] using h

def signedHistogram (n : ℕ) : List HistFold.Term :=
  HistFold.tally (HistFold.scale 2 (HardinSingle.histogram n) ++ HistFold.scale (-1) (histogram n))

theorem represents {n} (hn : 2 ≤ n) : HardinHistogram.Represents n (signedHistogram n) := by
  intro f
  change HistFold.eval f (signedHistogram n) = _
  rw [signedHistogram,HistFold.eval_tally,HistFold.eval_append,HistFold.eval_scale,HistFold.eval_scale,
    HardinSingle.eval_histogram hn,eval_histogram hn]
  ring
#print axioms represents
end HardinPairHistogram
