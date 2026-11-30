import paircert.Class1_3
import paircert.Describe02
import paircert.Describe03
import paircert.Describe04
import paircert.Describe05
import paircert.Describe06
import paircert.Describe08
import paircert.Describe09
import paircert.Describe10
import paircert.Describe11
namespace HardinPairEvent
open HardinPairMargin
def table1_3 := [desc110,desc108,desc106,desc265,desc104,desc102,desc100,desc263,desc334,desc98,desc96,desc94,desc92,desc140,desc148,desc371,desc344,desc295,desc157,desc164,desc172,desc352,desc303,desc180,desc187,desc311,desc195]
theorem rel1_3 : List.Forall₂ describes table1_3 (entries1_3.map OffsetRow.row) :=
  .cons describes110 (
  .cons describes108 (
  .cons describes106 (
  .cons describes265 (
  .cons describes104 (
  .cons describes102 (
  .cons describes100 (
  .cons describes263 (
  .cons describes334 (
  .cons describes98 (
  .cons describes96 (
  .cons describes94 (
  .cons describes92 (
  .cons describes140 (
  .cons describes148 (
  .cons describes371 (
  .cons describes344 (
  .cons describes295 (
  .cons describes157 (
  .cons describes164 (
  .cons describes172 (
  .cons describes352 (
  .cons describes303 (
  .cons describes180 (
  .cons describes187 (
  .cons describes311 (
  .cons describes195 (
  .nil)))))))))))))))))))))))))))
end HardinPairEvent
