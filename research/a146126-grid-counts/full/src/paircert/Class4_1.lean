import paircert.Templates
import paircert.Cert03
import paircert.Cert04
import paircert.Cert05
import paircert.Cert06
import paircert.Cert08
import paircert.Cert09
import paircert.Cert10
import paircert.Cert11
namespace HardinPairMargin
open HardinLattice HardinPairCodes
def offset4_1_0 : OffsetRow small4 small1 := ⟨(-3,0),pairRow196,by right; decide +kernel⟩
def offset4_1_1 : OffsetRow small4 small1 := ⟨(-3,1),pairRow312,by right; decide +kernel⟩
def offset4_1_2 : OffsetRow small4 small1 := ⟨(-2,-1),pairRow188,by right; decide +kernel⟩
def offset4_1_3 : OffsetRow small4 small1 := ⟨(-2,0),pairRow181,by right; decide +kernel⟩
def offset4_1_4 : OffsetRow small4 small1 := ⟨(-2,1),pairRow304,by right; decide +kernel⟩
def offset4_1_5 : OffsetRow small4 small1 := ⟨(-2,2),pairRow353,by right; decide +kernel⟩
def offset4_1_6 : OffsetRow small4 small1 := ⟨(-1,-2),pairRow173,by right; decide +kernel⟩
def offset4_1_7 : OffsetRow small4 small1 := ⟨(-1,-1),pairRow165,by right; decide +kernel⟩
def offset4_1_8 : OffsetRow small4 small1 := ⟨(-1,0),pairRow158,by right; decide +kernel⟩
def offset4_1_9 : OffsetRow small4 small1 := ⟨(-1,1),pairRow296,by right; decide +kernel⟩
def offset4_1_10 : OffsetRow small4 small1 := ⟨(-1,2),pairRow345,by right; decide +kernel⟩
def offset4_1_11 : OffsetRow small4 small1 := ⟨(-1,3),pairRow372,by right; decide +kernel⟩
def offset4_1_12 : OffsetRow small4 small1 := ⟨(0,-2),pairRow149,by right; decide +kernel⟩
def offset4_1_13 : OffsetRow small4 small1 := ⟨(0,-1),pairRow141,by right; decide +kernel⟩
def offset4_1_14 : OffsetRow small4 small1 := ⟨(0,0),pairRow111,by left; decide +kernel⟩
def offset4_1_15 : OffsetRow small4 small1 := ⟨(0,1),pairRow113,by left; decide +kernel⟩
def offset4_1_16 : OffsetRow small4 small1 := ⟨(0,2),pairRow115,by left; decide +kernel⟩
def offset4_1_17 : OffsetRow small4 small1 := ⟨(0,3),pairRow117,by left; decide +kernel⟩
def offset4_1_18 : OffsetRow small4 small1 := ⟨(1,-1),pairRow268,by left; decide +kernel⟩
def offset4_1_19 : OffsetRow small4 small1 := ⟨(1,0),pairRow119,by left; decide +kernel⟩
def offset4_1_20 : OffsetRow small4 small1 := ⟨(1,1),pairRow121,by left; decide +kernel⟩
def offset4_1_21 : OffsetRow small4 small1 := ⟨(1,2),pairRow123,by left; decide +kernel⟩
def offset4_1_22 : OffsetRow small4 small1 := ⟨(1,3),pairRow125,by left; decide +kernel⟩
def offset4_1_23 : OffsetRow small4 small1 := ⟨(2,0),pairRow127,by left; decide +kernel⟩
def offset4_1_24 : OffsetRow small4 small1 := ⟨(2,1),pairRow129,by left; decide +kernel⟩
def offset4_1_25 : OffsetRow small4 small1 := ⟨(2,2),pairRow131,by left; decide +kernel⟩
def offset4_1_26 : OffsetRow small4 small1 := ⟨(3,1),pairRow134,by left; decide +kernel⟩
def entries4_1 := [offset4_1_0,offset4_1_1,offset4_1_2,offset4_1_3,offset4_1_4,offset4_1_5,offset4_1_6,offset4_1_7,offset4_1_8,offset4_1_9,offset4_1_10,offset4_1_11,offset4_1_12,offset4_1_13,offset4_1_14,offset4_1_15,offset4_1_16,offset4_1_17,offset4_1_18,offset4_1_19,offset4_1_20,offset4_1_21,offset4_1_22,offset4_1_23,offset4_1_24,offset4_1_25,offset4_1_26]
def class4_1 : PairClass small4 small1 := ⟨entries4_1,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class4_1
