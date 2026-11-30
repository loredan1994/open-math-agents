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
def offset6_1_0 : OffsetRow small6 small1 := ⟨(-3,0),pairRow199,by right; decide +kernel⟩
def offset6_1_1 : OffsetRow small6 small1 := ⟨(-2,-1),pairRow192,by right; decide +kernel⟩
def offset6_1_2 : OffsetRow small6 small1 := ⟨(-2,0),pairRow184,by right; decide +kernel⟩
def offset6_1_3 : OffsetRow small6 small1 := ⟨(-2,1),pairRow307,by right; decide +kernel⟩
def offset6_1_4 : OffsetRow small6 small1 := ⟨(-1,-2),pairRow177,by right; decide +kernel⟩
def offset6_1_5 : OffsetRow small6 small1 := ⟨(-1,-1),pairRow169,by right; decide +kernel⟩
def offset6_1_6 : OffsetRow small6 small1 := ⟨(-1,0),pairRow161,by right; decide +kernel⟩
def offset6_1_7 : OffsetRow small6 small1 := ⟨(-1,1),pairRow299,by right; decide +kernel⟩
def offset6_1_8 : OffsetRow small6 small1 := ⟨(-1,2),pairRow348,by right; decide +kernel⟩
def offset6_1_9 : OffsetRow small6 small1 := ⟨(0,-2),pairRow153,by right; decide +kernel⟩
def offset6_1_10 : OffsetRow small6 small1 := ⟨(0,-1),pairRow145,by right; decide +kernel⟩
def offset6_1_11 : OffsetRow small6 small1 := ⟨(0,0),pairRow137,by right; decide +kernel⟩
def offset6_1_12 : OffsetRow small6 small1 := ⟨(0,1),pairRow224,by left; decide +kernel⟩
def offset6_1_13 : OffsetRow small6 small1 := ⟨(0,2),pairRow226,by left; decide +kernel⟩
def offset6_1_14 : OffsetRow small6 small1 := ⟨(1,-2),pairRow360,by left; decide +kernel⟩
def offset6_1_15 : OffsetRow small6 small1 := ⟨(1,-1),pairRow320,by left; decide +kernel⟩
def offset6_1_16 : OffsetRow small6 small1 := ⟨(1,0),pairRow228,by left; decide +kernel⟩
def offset6_1_17 : OffsetRow small6 small1 := ⟨(1,1),pairRow230,by left; decide +kernel⟩
def offset6_1_18 : OffsetRow small6 small1 := ⟨(1,2),pairRow232,by left; decide +kernel⟩
def offset6_1_19 : OffsetRow small6 small1 := ⟨(2,-2),pairRow362,by left; decide +kernel⟩
def offset6_1_20 : OffsetRow small6 small1 := ⟨(2,-1),pairRow322,by left; decide +kernel⟩
def offset6_1_21 : OffsetRow small6 small1 := ⟨(2,0),pairRow234,by left; decide +kernel⟩
def offset6_1_22 : OffsetRow small6 small1 := ⟨(2,1),pairRow236,by left; decide +kernel⟩
def offset6_1_23 : OffsetRow small6 small1 := ⟨(2,2),pairRow238,by left; decide +kernel⟩
def offset6_1_24 : OffsetRow small6 small1 := ⟨(3,-1),pairRow324,by left; decide +kernel⟩
def offset6_1_25 : OffsetRow small6 small1 := ⟨(3,0),pairRow240,by left; decide +kernel⟩
def offset6_1_26 : OffsetRow small6 small1 := ⟨(3,1),pairRow242,by left; decide +kernel⟩
def offset6_1_27 : OffsetRow small6 small1 := ⟨(4,0),pairRow244,by left; decide +kernel⟩
def entries6_1 := [offset6_1_0,offset6_1_1,offset6_1_2,offset6_1_3,offset6_1_4,offset6_1_5,offset6_1_6,offset6_1_7,offset6_1_8,offset6_1_9,offset6_1_10,offset6_1_11,offset6_1_12,offset6_1_13,offset6_1_14,offset6_1_15,offset6_1_16,offset6_1_17,offset6_1_18,offset6_1_19,offset6_1_20,offset6_1_21,offset6_1_22,offset6_1_23,offset6_1_24,offset6_1_25,offset6_1_26,offset6_1_27]
def class6_1 : PairClass small6 small1 := ⟨entries6_1,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class6_1
