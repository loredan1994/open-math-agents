import paircert.Templates
import paircert.Cert04
import paircert.Cert05
import paircert.Cert06
import paircert.Cert09
import paircert.Cert10
import paircert.Cert11
namespace HardinPairMargin
open HardinLattice HardinPairCodes
def offset1_5_0 : OffsetRow small1 small5 := ⟨(-3,-1),pairRow222,by right; decide +kernel⟩
def offset1_5_1 : OffsetRow small1 small5 := ⟨(-3,0),pairRow220,by right; decide +kernel⟩
def offset1_5_2 : OffsetRow small1 small5 := ⟨(-2,-2),pairRow218,by right; decide +kernel⟩
def offset1_5_3 : OffsetRow small1 small5 := ⟨(-2,-1),pairRow216,by right; decide +kernel⟩
def offset1_5_4 : OffsetRow small1 small5 := ⟨(-2,0),pairRow214,by right; decide +kernel⟩
def offset1_5_5 : OffsetRow small1 small5 := ⟨(-2,1),pairRow317,by right; decide +kernel⟩
def offset1_5_6 : OffsetRow small1 small5 := ⟨(-1,-3),pairRow212,by right; decide +kernel⟩
def offset1_5_7 : OffsetRow small1 small5 := ⟨(-1,-2),pairRow210,by right; decide +kernel⟩
def offset1_5_8 : OffsetRow small1 small5 := ⟨(-1,-1),pairRow208,by right; decide +kernel⟩
def offset1_5_9 : OffsetRow small1 small5 := ⟨(-1,0),pairRow206,by right; decide +kernel⟩
def offset1_5_10 : OffsetRow small1 small5 := ⟨(-1,1),pairRow315,by right; decide +kernel⟩
def offset1_5_11 : OffsetRow small1 small5 := ⟨(-1,2),pairRow357,by right; decide +kernel⟩
def offset1_5_12 : OffsetRow small1 small5 := ⟨(0,-3),pairRow204,by right; decide +kernel⟩
def offset1_5_13 : OffsetRow small1 small5 := ⟨(0,-2),pairRow203,by right; decide +kernel⟩
def offset1_5_14 : OffsetRow small1 small5 := ⟨(0,-1),pairRow201,by right; decide +kernel⟩
def offset1_5_15 : OffsetRow small1 small5 := ⟨(0,0),pairRow136,by left; decide +kernel⟩
def offset1_5_16 : OffsetRow small1 small5 := ⟨(0,1),pairRow144,by left; decide +kernel⟩
def offset1_5_17 : OffsetRow small1 small5 := ⟨(0,2),pairRow152,by left; decide +kernel⟩
def offset1_5_18 : OffsetRow small1 small5 := ⟨(1,-2),pairRow347,by left; decide +kernel⟩
def offset1_5_19 : OffsetRow small1 small5 := ⟨(1,-1),pairRow298,by left; decide +kernel⟩
def offset1_5_20 : OffsetRow small1 small5 := ⟨(1,0),pairRow160,by left; decide +kernel⟩
def offset1_5_21 : OffsetRow small1 small5 := ⟨(1,1),pairRow168,by left; decide +kernel⟩
def offset1_5_22 : OffsetRow small1 small5 := ⟨(1,2),pairRow176,by left; decide +kernel⟩
def offset1_5_23 : OffsetRow small1 small5 := ⟨(2,-1),pairRow306,by left; decide +kernel⟩
def offset1_5_24 : OffsetRow small1 small5 := ⟨(2,0),pairRow183,by left; decide +kernel⟩
def offset1_5_25 : OffsetRow small1 small5 := ⟨(2,1),pairRow191,by left; decide +kernel⟩
def offset1_5_26 : OffsetRow small1 small5 := ⟨(3,0),pairRow198,by left; decide +kernel⟩
def entries1_5 := [offset1_5_0,offset1_5_1,offset1_5_2,offset1_5_3,offset1_5_4,offset1_5_5,offset1_5_6,offset1_5_7,offset1_5_8,offset1_5_9,offset1_5_10,offset1_5_11,offset1_5_12,offset1_5_13,offset1_5_14,offset1_5_15,offset1_5_16,offset1_5_17,offset1_5_18,offset1_5_19,offset1_5_20,offset1_5_21,offset1_5_22,offset1_5_23,offset1_5_24,offset1_5_25,offset1_5_26]
def class1_5 : PairClass small1 small5 := ⟨entries1_5,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class1_5
