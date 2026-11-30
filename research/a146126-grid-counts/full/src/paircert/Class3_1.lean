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
def offset3_1_0 : OffsetRow small3 small1 := ⟨(-3,0),pairRow195,by right; decide +kernel⟩
def offset3_1_1 : OffsetRow small3 small1 := ⟨(-3,1),pairRow311,by right; decide +kernel⟩
def offset3_1_2 : OffsetRow small3 small1 := ⟨(-2,-1),pairRow187,by right; decide +kernel⟩
def offset3_1_3 : OffsetRow small3 small1 := ⟨(-2,0),pairRow180,by right; decide +kernel⟩
def offset3_1_4 : OffsetRow small3 small1 := ⟨(-2,1),pairRow303,by right; decide +kernel⟩
def offset3_1_5 : OffsetRow small3 small1 := ⟨(-2,2),pairRow352,by right; decide +kernel⟩
def offset3_1_6 : OffsetRow small3 small1 := ⟨(-1,-2),pairRow172,by right; decide +kernel⟩
def offset3_1_7 : OffsetRow small3 small1 := ⟨(-1,-1),pairRow164,by right; decide +kernel⟩
def offset3_1_8 : OffsetRow small3 small1 := ⟨(-1,0),pairRow157,by right; decide +kernel⟩
def offset3_1_9 : OffsetRow small3 small1 := ⟨(-1,1),pairRow295,by right; decide +kernel⟩
def offset3_1_10 : OffsetRow small3 small1 := ⟨(-1,2),pairRow344,by right; decide +kernel⟩
def offset3_1_11 : OffsetRow small3 small1 := ⟨(-1,3),pairRow371,by right; decide +kernel⟩
def offset3_1_12 : OffsetRow small3 small1 := ⟨(0,-2),pairRow148,by right; decide +kernel⟩
def offset3_1_13 : OffsetRow small3 small1 := ⟨(0,-1),pairRow140,by right; decide +kernel⟩
def offset3_1_14 : OffsetRow small3 small1 := ⟨(0,0),pairRow92,by left; decide +kernel⟩
def offset3_1_15 : OffsetRow small3 small1 := ⟨(0,1),pairRow94,by left; decide +kernel⟩
def offset3_1_16 : OffsetRow small3 small1 := ⟨(0,2),pairRow96,by left; decide +kernel⟩
def offset3_1_17 : OffsetRow small3 small1 := ⟨(0,3),pairRow98,by left; decide +kernel⟩
def offset3_1_18 : OffsetRow small3 small1 := ⟨(1,-2),pairRow334,by left; decide +kernel⟩
def offset3_1_19 : OffsetRow small3 small1 := ⟨(1,-1),pairRow263,by left; decide +kernel⟩
def offset3_1_20 : OffsetRow small3 small1 := ⟨(1,0),pairRow100,by left; decide +kernel⟩
def offset3_1_21 : OffsetRow small3 small1 := ⟨(1,1),pairRow102,by left; decide +kernel⟩
def offset3_1_22 : OffsetRow small3 small1 := ⟨(1,2),pairRow104,by left; decide +kernel⟩
def offset3_1_23 : OffsetRow small3 small1 := ⟨(2,-1),pairRow265,by left; decide +kernel⟩
def offset3_1_24 : OffsetRow small3 small1 := ⟨(2,0),pairRow106,by left; decide +kernel⟩
def offset3_1_25 : OffsetRow small3 small1 := ⟨(2,1),pairRow108,by left; decide +kernel⟩
def offset3_1_26 : OffsetRow small3 small1 := ⟨(3,0),pairRow110,by left; decide +kernel⟩
def entries3_1 := [offset3_1_0,offset3_1_1,offset3_1_2,offset3_1_3,offset3_1_4,offset3_1_5,offset3_1_6,offset3_1_7,offset3_1_8,offset3_1_9,offset3_1_10,offset3_1_11,offset3_1_12,offset3_1_13,offset3_1_14,offset3_1_15,offset3_1_16,offset3_1_17,offset3_1_18,offset3_1_19,offset3_1_20,offset3_1_21,offset3_1_22,offset3_1_23,offset3_1_24,offset3_1_25,offset3_1_26]
def class3_1 : PairClass small3 small1 := ⟨entries3_1,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class3_1
