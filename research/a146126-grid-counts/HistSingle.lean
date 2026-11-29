import Table
import HistFold
import BoardCoefficient
import PackedWindow

/-! An executable signed histogram of single connected placements with its exact linear statistic. -/
open Finset HardinGrow HardinLattice GridBoardCoefficient GridPacked
open private SquareWindows.window from OMAReductions.R_oeis_a146126_R1
namespace HardinSingle

def visible {n : ℕ} (ij : GridPacked.Axis) (p : Cell n) : Prop :=
  (ij.1 : ℕ) ≤ p.1.val ∧ p.1.val < ij.1.val+(n-2) ∧ (ij.2 : ℕ) ≤ p.2.val ∧ p.2.val < ij.2.val+(n-2)

instance {n} (ij : GridPacked.Axis) (p : Cell n) : Decidable (visible ij p) := by
  unfold visible; infer_instance

def key {n : ℕ} (b : HardinGrow.Placement n) : Nat :=
  encode 9 (fun i => (b.filter (fun p => visible (coord i) p)).card)

theorem key_eq {n} (b : HardinGrow.Placement n) : key b = pack (weight b) := by
  unfold key pack
  congr 1
  funext i
  change _ = (b ∩ SquareWindows.window n (coord i).1 (coord i).2).card
  congr 1
  ext p
  constructor
  · intro h
    obtain ⟨hp,hv⟩ := Finset.mem_filter.mp h
    exact Finset.mem_inter.mpr ⟨hp,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  · intro h
    obtain ⟨hp,hv⟩ := Finset.mem_inter.mp h
    exact Finset.mem_filter.mpr ⟨hp,(Finset.mem_filter.mp hv).2⟩

def keys (n : ℕ) : List ℕ := ((codes n).val.map fun z => key (draw z)).sort (· ≤ ·)

def histogram (n : ℕ) : List HistFold.Term := HistFold.tally ((keys n).map fun k => (k,1))

theorem eval_histogram {n : ℕ} (hn : 2 ≤ n) (f : ℕ → ℤ) :
    HistFold.eval f (histogram n) = ∑ b ∈ HardinGrow.allGood n, f (pack (weight b)) := by
  rw [histogram,HistFold.eval_tally]
  unfold HistFold.eval
  simp only [List.map_map,Function.comp_def,one_mul]
  have eq : (((keys n).map f) : Multiset ℤ) = (codes n).val.map (fun z => f (key (draw z))) := by
    rw [←Multiset.map_coe,keys,Multiset.sort_eq,Multiset.map_map]
    rfl
  have ek := congrArg Multiset.sum eq
  rw [Multiset.sum_coe] at ek
  change _ = ∑ z ∈ codes n, f (key (draw z)) at ek
  rw [ek]
  have e : HardinGrow.allGood n=usable n := by
    ext s
    rw [mem_allGood hn,mem_usable hn]
  rw [e,sum_codes]
  simp only [key_eq]

end HardinSingle
#print axioms HardinSingle.eval_histogram
