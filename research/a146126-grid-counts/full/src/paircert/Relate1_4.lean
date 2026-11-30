import paircert.Class1_4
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
def table1_4 := [desc134,desc131,desc129,desc127,desc125,desc123,desc121,desc119,desc268,desc117,desc115,desc113,desc111,desc141,desc149,desc372,desc345,desc296,desc158,desc165,desc173,desc353,desc304,desc181,desc188,desc312,desc196]
theorem rel1_4 : List.Forall₂ describes table1_4 (entries1_4.map OffsetRow.row) :=
  .cons describes134 (
  .cons describes131 (
  .cons describes129 (
  .cons describes127 (
  .cons describes125 (
  .cons describes123 (
  .cons describes121 (
  .cons describes119 (
  .cons describes268 (
  .cons describes117 (
  .cons describes115 (
  .cons describes113 (
  .cons describes111 (
  .cons describes141 (
  .cons describes149 (
  .cons describes372 (
  .cons describes345 (
  .cons describes296 (
  .cons describes158 (
  .cons describes165 (
  .cons describes173 (
  .cons describes353 (
  .cons describes304 (
  .cons describes181 (
  .cons describes188 (
  .cons describes312 (
  .cons describes196 (
  .nil)))))))))))))))))))))))))))
end HardinPairEvent
