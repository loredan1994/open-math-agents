import paircert.Templates
import paircert.Cert02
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
def offset1_3_0 : OffsetRow small1 small3 := ⟨(-3,0),pairRow110,by right; decide +kernel⟩
def offset1_3_1 : OffsetRow small1 small3 := ⟨(-2,-1),pairRow108,by right; decide +kernel⟩
def offset1_3_2 : OffsetRow small1 small3 := ⟨(-2,0),pairRow106,by right; decide +kernel⟩
def offset1_3_3 : OffsetRow small1 small3 := ⟨(-2,1),pairRow265,by right; decide +kernel⟩
def offset1_3_4 : OffsetRow small1 small3 := ⟨(-1,-2),pairRow104,by right; decide +kernel⟩
def offset1_3_5 : OffsetRow small1 small3 := ⟨(-1,-1),pairRow102,by right; decide +kernel⟩
def offset1_3_6 : OffsetRow small1 small3 := ⟨(-1,0),pairRow100,by right; decide +kernel⟩
def offset1_3_7 : OffsetRow small1 small3 := ⟨(-1,1),pairRow263,by right; decide +kernel⟩
def offset1_3_8 : OffsetRow small1 small3 := ⟨(-1,2),pairRow334,by right; decide +kernel⟩
def offset1_3_9 : OffsetRow small1 small3 := ⟨(0,-3),pairRow98,by right; decide +kernel⟩
def offset1_3_10 : OffsetRow small1 small3 := ⟨(0,-2),pairRow96,by right; decide +kernel⟩
def offset1_3_11 : OffsetRow small1 small3 := ⟨(0,-1),pairRow94,by right; decide +kernel⟩
def offset1_3_12 : OffsetRow small1 small3 := ⟨(0,0),pairRow92,by right; decide +kernel⟩
def offset1_3_13 : OffsetRow small1 small3 := ⟨(0,1),pairRow140,by left; decide +kernel⟩
def offset1_3_14 : OffsetRow small1 small3 := ⟨(0,2),pairRow148,by left; decide +kernel⟩
def offset1_3_15 : OffsetRow small1 small3 := ⟨(1,-3),pairRow371,by left; decide +kernel⟩
def offset1_3_16 : OffsetRow small1 small3 := ⟨(1,-2),pairRow344,by left; decide +kernel⟩
def offset1_3_17 : OffsetRow small1 small3 := ⟨(1,-1),pairRow295,by left; decide +kernel⟩
def offset1_3_18 : OffsetRow small1 small3 := ⟨(1,0),pairRow157,by left; decide +kernel⟩
def offset1_3_19 : OffsetRow small1 small3 := ⟨(1,1),pairRow164,by left; decide +kernel⟩
def offset1_3_20 : OffsetRow small1 small3 := ⟨(1,2),pairRow172,by left; decide +kernel⟩
def offset1_3_21 : OffsetRow small1 small3 := ⟨(2,-2),pairRow352,by left; decide +kernel⟩
def offset1_3_22 : OffsetRow small1 small3 := ⟨(2,-1),pairRow303,by left; decide +kernel⟩
def offset1_3_23 : OffsetRow small1 small3 := ⟨(2,0),pairRow180,by left; decide +kernel⟩
def offset1_3_24 : OffsetRow small1 small3 := ⟨(2,1),pairRow187,by left; decide +kernel⟩
def offset1_3_25 : OffsetRow small1 small3 := ⟨(3,-1),pairRow311,by left; decide +kernel⟩
def offset1_3_26 : OffsetRow small1 small3 := ⟨(3,0),pairRow195,by left; decide +kernel⟩
def entries1_3 := [offset1_3_0,offset1_3_1,offset1_3_2,offset1_3_3,offset1_3_4,offset1_3_5,offset1_3_6,offset1_3_7,offset1_3_8,offset1_3_9,offset1_3_10,offset1_3_11,offset1_3_12,offset1_3_13,offset1_3_14,offset1_3_15,offset1_3_16,offset1_3_17,offset1_3_18,offset1_3_19,offset1_3_20,offset1_3_21,offset1_3_22,offset1_3_23,offset1_3_24,offset1_3_25,offset1_3_26]
def class1_3 : PairClass small1 small3 := ⟨entries1_3,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class1_3
