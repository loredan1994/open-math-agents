import paircert.Ordered
import paircert.Relate0_0
import paircert.Relate0_1
import paircert.Relate0_2
import paircert.Relate0_3
import paircert.Relate0_4
import paircert.Relate0_5
import paircert.Relate0_6
import paircert.Relate0_7
import paircert.Relate1_0
import paircert.Relate1_1
import paircert.Relate1_2
import paircert.Relate1_3
import paircert.Relate1_4
import paircert.Relate1_5
import paircert.Relate1_6
import paircert.Relate1_7
import paircert.Relate2_0
import paircert.Relate2_1
import paircert.Relate3_0
import paircert.Relate3_1
import paircert.Relate4_0
import paircert.Relate4_1
import paircert.Relate5_0
import paircert.Relate5_1
import paircert.Relate6_0
import paircert.Relate6_1
import paircert.Relate7_0
import paircert.Relate7_1
namespace HardinPairEvent
open Finset HardinPairMargin HardinGrow HardinPairCodes HardinSingle GridBoardCoefficient
theorem relScores {n : ℕ} {a : List Descriptor} {b : List PairRow} (h : List.Forall₂ describes a b) (hn : 13 ≤ n) (f : ℕ → ℤ) :
    (a.map (fun d => score d n f)) = b.map (rowStat n f) := by
  induction h with
  | nil => rfl
  | cons head _ tail => simp only [List.map_cons,score_eq _ _ head n hn f,tail,rowStat]
def tableList0 := table0_0 ++ table0_1 ++ table0_2 ++ table0_3 ++ table0_4 ++ table0_5 ++ table0_6 ++ table0_7
def tableList1 := table1_0 ++ table1_1 ++ table1_2 ++ table1_3 ++ table1_4 ++ table1_5 ++ table1_6 ++ table1_7
def tableList2 := table2_0 ++ table2_1
def tableList3 := table3_0 ++ table3_1
def tableList4 := table4_0 ++ table4_1
def tableList5 := table5_0 ++ table5_1
def tableList6 := table6_0 ++ table6_1
def tableList7 := table7_0 ++ table7_1
def tables := tableList0 ++ tableList1 ++ tableList2 ++ tableList3 ++ tableList4 ++ tableList5 ++ tableList6 ++ tableList7
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem table_correct : List.ofFn (fun i : Fin 758 => descriptor i.val) = tables := by decide +kernel
theorem scores {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) :
    (tables.map (fun d => score d n f)).sum = (orderedRows.map (rowStat n f)).sum := by
  simp only [tables,orderedRows,tableList0,classList0,tableList1,classList1,tableList2,classList2,tableList3,classList3,tableList4,classList4,tableList5,classList5,tableList6,classList6,tableList7,classList7,List.map_append,relScores rel0_0 hn f,relScores rel0_1 hn f,relScores rel0_2 hn f,relScores rel0_3 hn f,relScores rel0_4 hn f,relScores rel0_5 hn f,relScores rel0_6 hn f,relScores rel0_7 hn f,relScores rel1_0 hn f,relScores rel1_1 hn f,relScores rel1_2 hn f,relScores rel1_3 hn f,relScores rel1_4 hn f,relScores rel1_5 hn f,relScores rel1_6 hn f,relScores rel1_7 hn f,relScores rel2_0 hn f,relScores rel2_1 hn f,relScores rel3_0 hn f,relScores rel3_1 hn f,relScores rel4_0 hn f,relScores rel4_1 hn f,relScores rel5_0 hn f,relScores rel5_1 hn f,relScores rel6_0 hn f,relScores rel6_1 hn f,relScores rel7_0 hn f,relScores rel7_1 hn f]
theorem actual {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) :
    ((List.range 18950).map (fun i => (event i).value n f)).sum =
      ∑ a ∈ allGood n, ∑ b ∈ nearbyPartners a, f (key a+key b) := by
  rw [ordered_sum hn f,←scores hn f,←table_correct,List.map_ofFn,List.sum_ofFn]
  have range_eq (m : ℕ) : List.range m=List.ofFn (fun q : Fin m => q.val) := by
    apply List.ext_getElem <;> simp
  change ((List.range (758*25)).map (fun i => (event i).value n f)).sum = _
  rw [range_eq,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply]
  rw [←(finProdFinEquiv (m:=758) (n:=25)).sum_comp (fun q : Fin (758*25) => (event q.val).value n f),Fintype.sum_prod_type]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  have e : (finProdFinEquiv (i,j)).val=25*i.val+j.val := by simp [finProdFinEquiv,Nat.add_comm]
  have div : (25*i.val+j.val)/25=i.val := by omega
  have mod : (25*i.val+j.val)%25=j.val := by omega
  simp only [event,e,div,mod]
end HardinPairEvent
#print axioms HardinPairEvent.actual
