import paircert.Templates
import paircert.Cert04
import paircert.Cert05
import paircert.Cert06
import paircert.Cert07
import paircert.Cert09
import paircert.Cert10
import paircert.Cert11
namespace HardinPairMargin
open HardinLattice HardinPairCodes
def offset1_6_0 : OffsetRow small1 small6 := ⟨(-4,0),pairRow244,by right; decide +kernel⟩
def offset1_6_1 : OffsetRow small1 small6 := ⟨(-3,-1),pairRow242,by right; decide +kernel⟩
def offset1_6_2 : OffsetRow small1 small6 := ⟨(-3,0),pairRow240,by right; decide +kernel⟩
def offset1_6_3 : OffsetRow small1 small6 := ⟨(-3,1),pairRow324,by right; decide +kernel⟩
def offset1_6_4 : OffsetRow small1 small6 := ⟨(-2,-2),pairRow238,by right; decide +kernel⟩
def offset1_6_5 : OffsetRow small1 small6 := ⟨(-2,-1),pairRow236,by right; decide +kernel⟩
def offset1_6_6 : OffsetRow small1 small6 := ⟨(-2,0),pairRow234,by right; decide +kernel⟩
def offset1_6_7 : OffsetRow small1 small6 := ⟨(-2,1),pairRow322,by right; decide +kernel⟩
def offset1_6_8 : OffsetRow small1 small6 := ⟨(-2,2),pairRow362,by right; decide +kernel⟩
def offset1_6_9 : OffsetRow small1 small6 := ⟨(-1,-2),pairRow232,by right; decide +kernel⟩
def offset1_6_10 : OffsetRow small1 small6 := ⟨(-1,-1),pairRow230,by right; decide +kernel⟩
def offset1_6_11 : OffsetRow small1 small6 := ⟨(-1,0),pairRow228,by right; decide +kernel⟩
def offset1_6_12 : OffsetRow small1 small6 := ⟨(-1,1),pairRow320,by right; decide +kernel⟩
def offset1_6_13 : OffsetRow small1 small6 := ⟨(-1,2),pairRow360,by right; decide +kernel⟩
def offset1_6_14 : OffsetRow small1 small6 := ⟨(0,-2),pairRow226,by right; decide +kernel⟩
def offset1_6_15 : OffsetRow small1 small6 := ⟨(0,-1),pairRow224,by right; decide +kernel⟩
def offset1_6_16 : OffsetRow small1 small6 := ⟨(0,0),pairRow137,by left; decide +kernel⟩
def offset1_6_17 : OffsetRow small1 small6 := ⟨(0,1),pairRow145,by left; decide +kernel⟩
def offset1_6_18 : OffsetRow small1 small6 := ⟨(0,2),pairRow153,by left; decide +kernel⟩
def offset1_6_19 : OffsetRow small1 small6 := ⟨(1,-2),pairRow348,by left; decide +kernel⟩
def offset1_6_20 : OffsetRow small1 small6 := ⟨(1,-1),pairRow299,by left; decide +kernel⟩
def offset1_6_21 : OffsetRow small1 small6 := ⟨(1,0),pairRow161,by left; decide +kernel⟩
def offset1_6_22 : OffsetRow small1 small6 := ⟨(1,1),pairRow169,by left; decide +kernel⟩
def offset1_6_23 : OffsetRow small1 small6 := ⟨(1,2),pairRow177,by left; decide +kernel⟩
def offset1_6_24 : OffsetRow small1 small6 := ⟨(2,-1),pairRow307,by left; decide +kernel⟩
def offset1_6_25 : OffsetRow small1 small6 := ⟨(2,0),pairRow184,by left; decide +kernel⟩
def offset1_6_26 : OffsetRow small1 small6 := ⟨(2,1),pairRow192,by left; decide +kernel⟩
def offset1_6_27 : OffsetRow small1 small6 := ⟨(3,0),pairRow199,by left; decide +kernel⟩
def entries1_6 := [offset1_6_0,offset1_6_1,offset1_6_2,offset1_6_3,offset1_6_4,offset1_6_5,offset1_6_6,offset1_6_7,offset1_6_8,offset1_6_9,offset1_6_10,offset1_6_11,offset1_6_12,offset1_6_13,offset1_6_14,offset1_6_15,offset1_6_16,offset1_6_17,offset1_6_18,offset1_6_19,offset1_6_20,offset1_6_21,offset1_6_22,offset1_6_23,offset1_6_24,offset1_6_25,offset1_6_26,offset1_6_27]
def class1_6 : PairClass small1 small6 := ⟨entries1_6,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class1_6
