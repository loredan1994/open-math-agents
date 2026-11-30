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
def offset1_2_0 : OffsetRow small1 small2 := ⟨(-2,-2),pairRow91,by right; decide +kernel⟩
def offset1_2_1 : OffsetRow small1 small2 := ⟨(-2,-1),pairRow89,by right; decide +kernel⟩
def offset1_2_2 : OffsetRow small1 small2 := ⟨(-2,0),pairRow87,by right; decide +kernel⟩
def offset1_2_3 : OffsetRow small1 small2 := ⟨(-1,-3),pairRow85,by right; decide +kernel⟩
def offset1_2_4 : OffsetRow small1 small2 := ⟨(-1,-2),pairRow83,by right; decide +kernel⟩
def offset1_2_5 : OffsetRow small1 small2 := ⟨(-1,-1),pairRow81,by right; decide +kernel⟩
def offset1_2_6 : OffsetRow small1 small2 := ⟨(-1,0),pairRow79,by right; decide +kernel⟩
def offset1_2_7 : OffsetRow small1 small2 := ⟨(-1,1),pairRow260,by right; decide +kernel⟩
def offset1_2_8 : OffsetRow small1 small2 := ⟨(0,-4),pairRow77,by right; decide +kernel⟩
def offset1_2_9 : OffsetRow small1 small2 := ⟨(0,-3),pairRow75,by right; decide +kernel⟩
def offset1_2_10 : OffsetRow small1 small2 := ⟨(0,-2),pairRow73,by right; decide +kernel⟩
def offset1_2_11 : OffsetRow small1 small2 := ⟨(0,-1),pairRow71,by right; decide +kernel⟩
def offset1_2_12 : OffsetRow small1 small2 := ⟨(0,0),pairRow69,by right; decide +kernel⟩
def offset1_2_13 : OffsetRow small1 small2 := ⟨(0,1),pairRow139,by left; decide +kernel⟩
def offset1_2_14 : OffsetRow small1 small2 := ⟨(0,2),pairRow147,by left; decide +kernel⟩
def offset1_2_15 : OffsetRow small1 small2 := ⟨(1,-4),pairRow379,by left; decide +kernel⟩
def offset1_2_16 : OffsetRow small1 small2 := ⟨(1,-3),pairRow370,by left; decide +kernel⟩
def offset1_2_17 : OffsetRow small1 small2 := ⟨(1,-2),pairRow343,by left; decide +kernel⟩
def offset1_2_18 : OffsetRow small1 small2 := ⟨(1,-1),pairRow294,by left; decide +kernel⟩
def offset1_2_19 : OffsetRow small1 small2 := ⟨(1,0),pairRow156,by left; decide +kernel⟩
def offset1_2_20 : OffsetRow small1 small2 := ⟨(1,1),pairRow163,by left; decide +kernel⟩
def offset1_2_21 : OffsetRow small1 small2 := ⟨(1,2),pairRow171,by left; decide +kernel⟩
def offset1_2_22 : OffsetRow small1 small2 := ⟨(2,-3),pairRow374,by left; decide +kernel⟩
def offset1_2_23 : OffsetRow small1 small2 := ⟨(2,-2),pairRow351,by left; decide +kernel⟩
def offset1_2_24 : OffsetRow small1 small2 := ⟨(2,-1),pairRow302,by left; decide +kernel⟩
def offset1_2_25 : OffsetRow small1 small2 := ⟨(2,0),pairRow179,by left; decide +kernel⟩
def offset1_2_26 : OffsetRow small1 small2 := ⟨(2,1),pairRow186,by left; decide +kernel⟩
def offset1_2_27 : OffsetRow small1 small2 := ⟨(3,-2),pairRow355,by left; decide +kernel⟩
def offset1_2_28 : OffsetRow small1 small2 := ⟨(3,-1),pairRow310,by left; decide +kernel⟩
def offset1_2_29 : OffsetRow small1 small2 := ⟨(3,0),pairRow194,by left; decide +kernel⟩
def entries1_2 := [offset1_2_0,offset1_2_1,offset1_2_2,offset1_2_3,offset1_2_4,offset1_2_5,offset1_2_6,offset1_2_7,offset1_2_8,offset1_2_9,offset1_2_10,offset1_2_11,offset1_2_12,offset1_2_13,offset1_2_14,offset1_2_15,offset1_2_16,offset1_2_17,offset1_2_18,offset1_2_19,offset1_2_20,offset1_2_21,offset1_2_22,offset1_2_23,offset1_2_24,offset1_2_25,offset1_2_26,offset1_2_27,offset1_2_28,offset1_2_29]
def class1_2 : PairClass small1 small2 := ⟨entries1_2,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class1_2
