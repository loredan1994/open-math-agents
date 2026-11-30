import paircert.Templates
import paircert.Cert02
import paircert.Cert04
import paircert.Cert05
import paircert.Cert06
import paircert.Cert08
import paircert.Cert09
import paircert.Cert10
import paircert.Cert11
namespace HardinPairMargin
open HardinLattice HardinPairCodes
def offset2_1_0 : OffsetRow small2 small1 := ⟨(-3,0),pairRow194,by right; decide +kernel⟩
def offset2_1_1 : OffsetRow small2 small1 := ⟨(-3,1),pairRow310,by right; decide +kernel⟩
def offset2_1_2 : OffsetRow small2 small1 := ⟨(-3,2),pairRow355,by right; decide +kernel⟩
def offset2_1_3 : OffsetRow small2 small1 := ⟨(-2,-1),pairRow186,by right; decide +kernel⟩
def offset2_1_4 : OffsetRow small2 small1 := ⟨(-2,0),pairRow179,by right; decide +kernel⟩
def offset2_1_5 : OffsetRow small2 small1 := ⟨(-2,1),pairRow302,by right; decide +kernel⟩
def offset2_1_6 : OffsetRow small2 small1 := ⟨(-2,2),pairRow351,by right; decide +kernel⟩
def offset2_1_7 : OffsetRow small2 small1 := ⟨(-2,3),pairRow374,by right; decide +kernel⟩
def offset2_1_8 : OffsetRow small2 small1 := ⟨(-1,-2),pairRow171,by right; decide +kernel⟩
def offset2_1_9 : OffsetRow small2 small1 := ⟨(-1,-1),pairRow163,by right; decide +kernel⟩
def offset2_1_10 : OffsetRow small2 small1 := ⟨(-1,0),pairRow156,by right; decide +kernel⟩
def offset2_1_11 : OffsetRow small2 small1 := ⟨(-1,1),pairRow294,by right; decide +kernel⟩
def offset2_1_12 : OffsetRow small2 small1 := ⟨(-1,2),pairRow343,by right; decide +kernel⟩
def offset2_1_13 : OffsetRow small2 small1 := ⟨(-1,3),pairRow370,by right; decide +kernel⟩
def offset2_1_14 : OffsetRow small2 small1 := ⟨(-1,4),pairRow379,by right; decide +kernel⟩
def offset2_1_15 : OffsetRow small2 small1 := ⟨(0,-2),pairRow147,by right; decide +kernel⟩
def offset2_1_16 : OffsetRow small2 small1 := ⟨(0,-1),pairRow139,by right; decide +kernel⟩
def offset2_1_17 : OffsetRow small2 small1 := ⟨(0,0),pairRow69,by left; decide +kernel⟩
def offset2_1_18 : OffsetRow small2 small1 := ⟨(0,1),pairRow71,by left; decide +kernel⟩
def offset2_1_19 : OffsetRow small2 small1 := ⟨(0,2),pairRow73,by left; decide +kernel⟩
def offset2_1_20 : OffsetRow small2 small1 := ⟨(0,3),pairRow75,by left; decide +kernel⟩
def offset2_1_21 : OffsetRow small2 small1 := ⟨(0,4),pairRow77,by left; decide +kernel⟩
def offset2_1_22 : OffsetRow small2 small1 := ⟨(1,-1),pairRow260,by left; decide +kernel⟩
def offset2_1_23 : OffsetRow small2 small1 := ⟨(1,0),pairRow79,by left; decide +kernel⟩
def offset2_1_24 : OffsetRow small2 small1 := ⟨(1,1),pairRow81,by left; decide +kernel⟩
def offset2_1_25 : OffsetRow small2 small1 := ⟨(1,2),pairRow83,by left; decide +kernel⟩
def offset2_1_26 : OffsetRow small2 small1 := ⟨(1,3),pairRow85,by left; decide +kernel⟩
def offset2_1_27 : OffsetRow small2 small1 := ⟨(2,0),pairRow87,by left; decide +kernel⟩
def offset2_1_28 : OffsetRow small2 small1 := ⟨(2,1),pairRow89,by left; decide +kernel⟩
def offset2_1_29 : OffsetRow small2 small1 := ⟨(2,2),pairRow91,by left; decide +kernel⟩
def entries2_1 := [offset2_1_0,offset2_1_1,offset2_1_2,offset2_1_3,offset2_1_4,offset2_1_5,offset2_1_6,offset2_1_7,offset2_1_8,offset2_1_9,offset2_1_10,offset2_1_11,offset2_1_12,offset2_1_13,offset2_1_14,offset2_1_15,offset2_1_16,offset2_1_17,offset2_1_18,offset2_1_19,offset2_1_20,offset2_1_21,offset2_1_22,offset2_1_23,offset2_1_24,offset2_1_25,offset2_1_26,offset2_1_27,offset2_1_28,offset2_1_29]
def class2_1 : PairClass small2 small1 := ⟨entries2_1,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class2_1
