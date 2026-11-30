import paircert.Class1_2
import paircert.Describe02
import paircert.Describe04
import paircert.Describe05
import paircert.Describe06
import paircert.Describe08
import paircert.Describe09
import paircert.Describe10
import paircert.Describe11
namespace HardinPairEvent
open HardinPairMargin
def table1_2 := [desc91,desc89,desc87,desc85,desc83,desc81,desc79,desc260,desc77,desc75,desc73,desc71,desc69,desc139,desc147,desc379,desc370,desc343,desc294,desc156,desc163,desc171,desc374,desc351,desc302,desc179,desc186,desc355,desc310,desc194]
theorem rel1_2 : List.Forall₂ describes table1_2 (entries1_2.map OffsetRow.row) :=
  .cons describes91 (
  .cons describes89 (
  .cons describes87 (
  .cons describes85 (
  .cons describes83 (
  .cons describes81 (
  .cons describes79 (
  .cons describes260 (
  .cons describes77 (
  .cons describes75 (
  .cons describes73 (
  .cons describes71 (
  .cons describes69 (
  .cons describes139 (
  .cons describes147 (
  .cons describes379 (
  .cons describes370 (
  .cons describes343 (
  .cons describes294 (
  .cons describes156 (
  .cons describes163 (
  .cons describes171 (
  .cons describes374 (
  .cons describes351 (
  .cons describes302 (
  .cons describes179 (
  .cons describes186 (
  .cons describes355 (
  .cons describes310 (
  .cons describes194 (
  .nil))))))))))))))))))))))))))))))
end HardinPairEvent
