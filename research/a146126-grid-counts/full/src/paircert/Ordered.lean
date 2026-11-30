import paircert.Class0_0
import paircert.Class0_1
import paircert.Class0_2
import paircert.Class0_3
import paircert.Class0_4
import paircert.Class0_5
import paircert.Class0_6
import paircert.Class0_7
import paircert.Class1_0
import paircert.Class1_1
import paircert.Class1_2
import paircert.Class1_3
import paircert.Class1_4
import paircert.Class1_5
import paircert.Class1_6
import paircert.Class1_7
import paircert.Class2_0
import paircert.Class2_1
import paircert.Class3_0
import paircert.Class3_1
import paircert.Class4_0
import paircert.Class4_1
import paircert.Class5_0
import paircert.Class5_1
import paircert.Class6_0
import paircert.Class6_1
import paircert.Class7_0
import paircert.Class7_1
namespace HardinPairMargin
open Finset HardinLattice HardinSingle HardinPairCodes HardinGrow GridBoardCoefficient
open scoped Classical
def rowStat (n : ℕ) (f : ℕ → ℤ) (r : PairRow) : ℤ := HistFold.eval (polyFun n f) (rowPoly r)
theorem memSmall0 : small0 ∈ smallTemplates := by rw [←smallList_covers]; decide +kernel
theorem memSmall1 : small1 ∈ smallTemplates := by rw [←smallList_covers]; decide +kernel
theorem memSmall2 : small2 ∈ smallTemplates := by rw [←smallList_covers]; decide +kernel
theorem memSmall3 : small3 ∈ smallTemplates := by rw [←smallList_covers]; decide +kernel
theorem memSmall4 : small4 ∈ smallTemplates := by rw [←smallList_covers]; decide +kernel
theorem memSmall5 : small5 ∈ smallTemplates := by rw [←smallList_covers]; decide +kernel
theorem memSmall6 : small6 ∈ smallTemplates := by rw [←smallList_covers]; decide +kernel
theorem memSmall7 : small7 ∈ smallTemplates := by rw [←smallList_covers]; decide +kernel
theorem stat0_0 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small0.card+small0.card≤5 then fixed n small0 small0 f else 0) = (entries0_0.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall0 memSmall0 class0_0 f
theorem stat0_1 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small0.card+small1.card≤5 then fixed n small0 small1 f else 0) = (entries0_1.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall0 memSmall1 class0_1 f
theorem stat0_2 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small0.card+small2.card≤5 then fixed n small0 small2 f else 0) = (entries0_2.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall0 memSmall2 class0_2 f
theorem stat0_3 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small0.card+small3.card≤5 then fixed n small0 small3 f else 0) = (entries0_3.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall0 memSmall3 class0_3 f
theorem stat0_4 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small0.card+small4.card≤5 then fixed n small0 small4 f else 0) = (entries0_4.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall0 memSmall4 class0_4 f
theorem stat0_5 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small0.card+small5.card≤5 then fixed n small0 small5 f else 0) = (entries0_5.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall0 memSmall5 class0_5 f
theorem stat0_6 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small0.card+small6.card≤5 then fixed n small0 small6 f else 0) = (entries0_6.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall0 memSmall6 class0_6 f
theorem stat0_7 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small0.card+small7.card≤5 then fixed n small0 small7 f else 0) = (entries0_7.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall0 memSmall7 class0_7 f
theorem stat1_0 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small1.card+small0.card≤5 then fixed n small1 small0 f else 0) = (entries1_0.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall1 memSmall0 class1_0 f
theorem stat1_1 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small1.card+small1.card≤5 then fixed n small1 small1 f else 0) = (entries1_1.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall1 memSmall1 class1_1 f
theorem stat1_2 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small1.card+small2.card≤5 then fixed n small1 small2 f else 0) = (entries1_2.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall1 memSmall2 class1_2 f
theorem stat1_3 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small1.card+small3.card≤5 then fixed n small1 small3 f else 0) = (entries1_3.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall1 memSmall3 class1_3 f
theorem stat1_4 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small1.card+small4.card≤5 then fixed n small1 small4 f else 0) = (entries1_4.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall1 memSmall4 class1_4 f
theorem stat1_5 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small1.card+small5.card≤5 then fixed n small1 small5 f else 0) = (entries1_5.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall1 memSmall5 class1_5 f
theorem stat1_6 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small1.card+small6.card≤5 then fixed n small1 small6 f else 0) = (entries1_6.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall1 memSmall6 class1_6 f
theorem stat1_7 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small1.card+small7.card≤5 then fixed n small1 small7 f else 0) = (entries1_7.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall1 memSmall7 class1_7 f
theorem stat2_0 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small2.card+small0.card≤5 then fixed n small2 small0 f else 0) = (entries2_0.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall2 memSmall0 class2_0 f
theorem stat2_1 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small2.card+small1.card≤5 then fixed n small2 small1 f else 0) = (entries2_1.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall2 memSmall1 class2_1 f
theorem stat2_2 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small2.card+small2.card≤5 then fixed n small2 small2 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat2_3 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small2.card+small3.card≤5 then fixed n small2 small3 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat2_4 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small2.card+small4.card≤5 then fixed n small2 small4 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat2_5 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small2.card+small5.card≤5 then fixed n small2 small5 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat2_6 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small2.card+small6.card≤5 then fixed n small2 small6 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat2_7 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small2.card+small7.card≤5 then fixed n small2 small7 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat3_0 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small3.card+small0.card≤5 then fixed n small3 small0 f else 0) = (entries3_0.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall3 memSmall0 class3_0 f
theorem stat3_1 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small3.card+small1.card≤5 then fixed n small3 small1 f else 0) = (entries3_1.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall3 memSmall1 class3_1 f
theorem stat3_2 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small3.card+small2.card≤5 then fixed n small3 small2 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat3_3 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small3.card+small3.card≤5 then fixed n small3 small3 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat3_4 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small3.card+small4.card≤5 then fixed n small3 small4 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat3_5 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small3.card+small5.card≤5 then fixed n small3 small5 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat3_6 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small3.card+small6.card≤5 then fixed n small3 small6 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat3_7 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small3.card+small7.card≤5 then fixed n small3 small7 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat4_0 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small4.card+small0.card≤5 then fixed n small4 small0 f else 0) = (entries4_0.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall4 memSmall0 class4_0 f
theorem stat4_1 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small4.card+small1.card≤5 then fixed n small4 small1 f else 0) = (entries4_1.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall4 memSmall1 class4_1 f
theorem stat4_2 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small4.card+small2.card≤5 then fixed n small4 small2 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat4_3 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small4.card+small3.card≤5 then fixed n small4 small3 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat4_4 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small4.card+small4.card≤5 then fixed n small4 small4 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat4_5 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small4.card+small5.card≤5 then fixed n small4 small5 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat4_6 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small4.card+small6.card≤5 then fixed n small4 small6 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat4_7 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small4.card+small7.card≤5 then fixed n small4 small7 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat5_0 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small5.card+small0.card≤5 then fixed n small5 small0 f else 0) = (entries5_0.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall5 memSmall0 class5_0 f
theorem stat5_1 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small5.card+small1.card≤5 then fixed n small5 small1 f else 0) = (entries5_1.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall5 memSmall1 class5_1 f
theorem stat5_2 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small5.card+small2.card≤5 then fixed n small5 small2 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat5_3 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small5.card+small3.card≤5 then fixed n small5 small3 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat5_4 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small5.card+small4.card≤5 then fixed n small5 small4 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat5_5 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small5.card+small5.card≤5 then fixed n small5 small5 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat5_6 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small5.card+small6.card≤5 then fixed n small5 small6 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat5_7 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small5.card+small7.card≤5 then fixed n small5 small7 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat6_0 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small6.card+small0.card≤5 then fixed n small6 small0 f else 0) = (entries6_0.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall6 memSmall0 class6_0 f
theorem stat6_1 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small6.card+small1.card≤5 then fixed n small6 small1 f else 0) = (entries6_1.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall6 memSmall1 class6_1 f
theorem stat6_2 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small6.card+small2.card≤5 then fixed n small6 small2 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat6_3 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small6.card+small3.card≤5 then fixed n small6 small3 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat6_4 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small6.card+small4.card≤5 then fixed n small6 small4 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat6_5 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small6.card+small5.card≤5 then fixed n small6 small5 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat6_6 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small6.card+small6.card≤5 then fixed n small6 small6 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat6_7 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small6.card+small7.card≤5 then fixed n small6 small7 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat7_0 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small7.card+small0.card≤5 then fixed n small7 small0 f else 0) = (entries7_0.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall7 memSmall0 class7_0 f
theorem stat7_1 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small7.card+small1.card≤5 then fixed n small7 small1 f else 0) = (entries7_1.map (fun e => rowStat n f e.row)).sum := by
  rw [if_pos (by decide +kernel)]
  exact classSum hn memSmall7 memSmall1 class7_1 f
theorem stat7_2 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small7.card+small2.card≤5 then fixed n small7 small2 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat7_3 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small7.card+small3.card≤5 then fixed n small7 small3 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat7_4 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small7.card+small4.card≤5 then fixed n small7 small4 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat7_5 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small7.card+small5.card≤5 then fixed n small7 small5 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat7_6 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small7.card+small6.card≤5 then fixed n small7 small6 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
theorem stat7_7 {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) : (if small7.card+small7.card≤5 then fixed n small7 small7 f else 0) = 0 := by
  exact if_neg (by decide +kernel)
def classList0 : List PairRow := (entries0_0.map OffsetRow.row) ++ (entries0_1.map OffsetRow.row) ++ (entries0_2.map OffsetRow.row) ++ (entries0_3.map OffsetRow.row) ++ (entries0_4.map OffsetRow.row) ++ (entries0_5.map OffsetRow.row) ++ (entries0_6.map OffsetRow.row) ++ (entries0_7.map OffsetRow.row)
def classList1 : List PairRow := (entries1_0.map OffsetRow.row) ++ (entries1_1.map OffsetRow.row) ++ (entries1_2.map OffsetRow.row) ++ (entries1_3.map OffsetRow.row) ++ (entries1_4.map OffsetRow.row) ++ (entries1_5.map OffsetRow.row) ++ (entries1_6.map OffsetRow.row) ++ (entries1_7.map OffsetRow.row)
def classList2 : List PairRow := (entries2_0.map OffsetRow.row) ++ (entries2_1.map OffsetRow.row)
def classList3 : List PairRow := (entries3_0.map OffsetRow.row) ++ (entries3_1.map OffsetRow.row)
def classList4 : List PairRow := (entries4_0.map OffsetRow.row) ++ (entries4_1.map OffsetRow.row)
def classList5 : List PairRow := (entries5_0.map OffsetRow.row) ++ (entries5_1.map OffsetRow.row)
def classList6 : List PairRow := (entries6_0.map OffsetRow.row) ++ (entries6_1.map OffsetRow.row)
def classList7 : List PairRow := (entries7_0.map OffsetRow.row) ++ (entries7_1.map OffsetRow.row)
def orderedRows : List PairRow := classList0 ++ classList1 ++ classList2 ++ classList3 ++ classList4 ++ classList5 ++ classList6 ++ classList7
theorem ordered_sum {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) :
    (∑ a ∈ allGood n, ∑ b ∈ nearbyPartners a, f (key a+key b)) =
      (orderedRows.map (rowStat n f)).sum := by
  rw [enumerate n (by omega) f,←smallList_covers]
  simp_rw [List.sum_toFinset _ smallList_nodup]
  simp only [smallList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,stat0_0 hn f,stat0_1 hn f,stat0_2 hn f,stat0_3 hn f,stat0_4 hn f,stat0_5 hn f,stat0_6 hn f,stat0_7 hn f,stat1_0 hn f,stat1_1 hn f,stat1_2 hn f,stat1_3 hn f,stat1_4 hn f,stat1_5 hn f,stat1_6 hn f,stat1_7 hn f,stat2_0 hn f,stat2_1 hn f,stat2_2 hn f,stat2_3 hn f,stat2_4 hn f,stat2_5 hn f,stat2_6 hn f,stat2_7 hn f,stat3_0 hn f,stat3_1 hn f,stat3_2 hn f,stat3_3 hn f,stat3_4 hn f,stat3_5 hn f,stat3_6 hn f,stat3_7 hn f,stat4_0 hn f,stat4_1 hn f,stat4_2 hn f,stat4_3 hn f,stat4_4 hn f,stat4_5 hn f,stat4_6 hn f,stat4_7 hn f,stat5_0 hn f,stat5_1 hn f,stat5_2 hn f,stat5_3 hn f,stat5_4 hn f,stat5_5 hn f,stat5_6 hn f,stat5_7 hn f,stat6_0 hn f,stat6_1 hn f,stat6_2 hn f,stat6_3 hn f,stat6_4 hn f,stat6_5 hn f,stat6_6 hn f,stat6_7 hn f,stat7_0 hn f,stat7_1 hn f,stat7_2 hn f,stat7_3 hn f,stat7_4 hn f,stat7_5 hn f,stat7_6 hn f,stat7_7 hn f]
  simp only [orderedRows,classList0,classList1,classList2,classList3,classList4,classList5,classList6,classList7,List.map_append,List.sum_append,List.map_map,Function.comp_def,zero_add,add_zero,add_assoc]
end HardinPairMargin
#print axioms HardinPairMargin.ordered_sum
