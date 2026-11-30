import paircert.Templates
import paircert.Cert04
import paircert.Cert05
import paircert.Cert06
import paircert.Cert09
import paircert.Cert10
import paircert.Cert11
namespace HardinPairMargin
open HardinLattice HardinPairCodes
def offset5_1_0 : OffsetRow small5 small1 := ⟨(-3,0),pairRow198,by right; decide +kernel⟩
def offset5_1_1 : OffsetRow small5 small1 := ⟨(-2,-1),pairRow191,by right; decide +kernel⟩
def offset5_1_2 : OffsetRow small5 small1 := ⟨(-2,0),pairRow183,by right; decide +kernel⟩
def offset5_1_3 : OffsetRow small5 small1 := ⟨(-2,1),pairRow306,by right; decide +kernel⟩
def offset5_1_4 : OffsetRow small5 small1 := ⟨(-1,-2),pairRow176,by right; decide +kernel⟩
def offset5_1_5 : OffsetRow small5 small1 := ⟨(-1,-1),pairRow168,by right; decide +kernel⟩
def offset5_1_6 : OffsetRow small5 small1 := ⟨(-1,0),pairRow160,by right; decide +kernel⟩
def offset5_1_7 : OffsetRow small5 small1 := ⟨(-1,1),pairRow298,by right; decide +kernel⟩
def offset5_1_8 : OffsetRow small5 small1 := ⟨(-1,2),pairRow347,by right; decide +kernel⟩
def offset5_1_9 : OffsetRow small5 small1 := ⟨(0,-2),pairRow152,by right; decide +kernel⟩
def offset5_1_10 : OffsetRow small5 small1 := ⟨(0,-1),pairRow144,by right; decide +kernel⟩
def offset5_1_11 : OffsetRow small5 small1 := ⟨(0,0),pairRow136,by right; decide +kernel⟩
def offset5_1_12 : OffsetRow small5 small1 := ⟨(0,1),pairRow201,by left; decide +kernel⟩
def offset5_1_13 : OffsetRow small5 small1 := ⟨(0,2),pairRow203,by left; decide +kernel⟩
def offset5_1_14 : OffsetRow small5 small1 := ⟨(0,3),pairRow204,by left; decide +kernel⟩
def offset5_1_15 : OffsetRow small5 small1 := ⟨(1,-2),pairRow357,by left; decide +kernel⟩
def offset5_1_16 : OffsetRow small5 small1 := ⟨(1,-1),pairRow315,by left; decide +kernel⟩
def offset5_1_17 : OffsetRow small5 small1 := ⟨(1,0),pairRow206,by left; decide +kernel⟩
def offset5_1_18 : OffsetRow small5 small1 := ⟨(1,1),pairRow208,by left; decide +kernel⟩
def offset5_1_19 : OffsetRow small5 small1 := ⟨(1,2),pairRow210,by left; decide +kernel⟩
def offset5_1_20 : OffsetRow small5 small1 := ⟨(1,3),pairRow212,by left; decide +kernel⟩
def offset5_1_21 : OffsetRow small5 small1 := ⟨(2,-1),pairRow317,by left; decide +kernel⟩
def offset5_1_22 : OffsetRow small5 small1 := ⟨(2,0),pairRow214,by left; decide +kernel⟩
def offset5_1_23 : OffsetRow small5 small1 := ⟨(2,1),pairRow216,by left; decide +kernel⟩
def offset5_1_24 : OffsetRow small5 small1 := ⟨(2,2),pairRow218,by left; decide +kernel⟩
def offset5_1_25 : OffsetRow small5 small1 := ⟨(3,0),pairRow220,by left; decide +kernel⟩
def offset5_1_26 : OffsetRow small5 small1 := ⟨(3,1),pairRow222,by left; decide +kernel⟩
def entries5_1 := [offset5_1_0,offset5_1_1,offset5_1_2,offset5_1_3,offset5_1_4,offset5_1_5,offset5_1_6,offset5_1_7,offset5_1_8,offset5_1_9,offset5_1_10,offset5_1_11,offset5_1_12,offset5_1_13,offset5_1_14,offset5_1_15,offset5_1_16,offset5_1_17,offset5_1_18,offset5_1_19,offset5_1_20,offset5_1_21,offset5_1_22,offset5_1_23,offset5_1_24,offset5_1_25,offset5_1_26]
def class5_1 : PairClass small5 small1 := ⟨entries5_1,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class5_1
