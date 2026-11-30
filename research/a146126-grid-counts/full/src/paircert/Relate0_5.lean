import paircert.Class0_5
import paircert.Describe00
import paircert.Describe01
import paircert.Describe02
import paircert.Describe06
import paircert.Describe07
import paircert.Describe09
import paircert.Describe11
namespace HardinPairEvent
open HardinPairMargin
def table0_5 := [desc221,desc219,desc318,desc217,desc215,desc213,desc316,desc358,desc211,desc209,desc207,desc205,desc314,desc356,desc375,desc202,desc200,desc5,desc13,desc21,desc29,desc251,desc36,desc44,desc52,desc59,desc67]
theorem rel0_5 : List.Forall₂ describes table0_5 (entries0_5.map OffsetRow.row) :=
  .cons describes221 (
  .cons describes219 (
  .cons describes318 (
  .cons describes217 (
  .cons describes215 (
  .cons describes213 (
  .cons describes316 (
  .cons describes358 (
  .cons describes211 (
  .cons describes209 (
  .cons describes207 (
  .cons describes205 (
  .cons describes314 (
  .cons describes356 (
  .cons describes375 (
  .cons describes202 (
  .cons describes200 (
  .cons describes5 (
  .cons describes13 (
  .cons describes21 (
  .cons describes29 (
  .cons describes251 (
  .cons describes36 (
  .cons describes44 (
  .cons describes52 (
  .cons describes59 (
  .cons describes67 (
  .nil)))))))))))))))))))))))))))
end HardinPairEvent
